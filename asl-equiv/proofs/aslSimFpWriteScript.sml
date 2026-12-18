Theory aslSimFpWrite
Ancestors aslSimScalarFp aslFpStatus aslCompleteBranchEffects aslMemLemmas arm64Isa
Libs aslEvalLib intLib wordsLib

Triviality word64_write_from_zero:
  word_modify (λi. COND (i ≤ 63) ((x:word64) ' i)) (0w:word64) = x
Proof
  srw_tac [fcpLib.FCP_ss, wordsLib.SIZES_ss, numSimps.ARITH_ss]
    [wordsTheory.word_modify_def, wordsTheory.word_index]
QED

Triviality word128_write64_zero_upper:
  (w2w (word_modify (λi. COND (i ≤ 63) ((x:word64) ' i))
      (set_subrange_zeros 2048 (z:2048 word) 127 64)) : word128) = w2w x
Proof
  simp_tac (bool_ss ++ intSimps.INT_REDUCE_ss)
    [armv9_p1Theory.set_subrange_zeros_def, armv9_p1Theory.set_slice_zeros_def,
     sail2_operators_mwordsTheory.and_vec_def, sail2_operators_mwordsTheory.not_vec_def,
     LET_THM] >>
  PURE_REWRITE_TAC [EVAL ``slice_mask 2048 64 64 : 2048 word``] >>
  PURE_ONCE_REWRITE_TAC [GSYM (EVAL ``words$word_lsl (i2w 18446744073709551615 : 2048 word) 64``)] >>
  PURE_ONCE_REWRITE_TAC [wordsTheory.WORD_AND_COMM] >>
  MATCH_ACCEPT_TAC w2w_write_low64
QED

val vector_simps =
  [sail2_valuesTheory.update_list_dec_def, sail2_valuesTheory.update_list_inc_def,
   sail2_operators_mwordsTheory.zero_extend_def,
   sail2_operators_mwordsTheory.update_subrange_vec_dec_def,
   wordsTheory.bit_field_insert_def,
   sail2_valuesTheory.nat_of_int_def, listTheory.LENGTH_LUPDATE,
   Num_ABS_31_w2n, aslMemLemmasTheory.vreg_index_cond,
   EVAL ``i2w 0 : word64``, EVAL ``i2w 0 : word128``,
   word64_write_from_zero, word128_write64_from_zero, vreg_write128,
   low64_word_bits, wordsTheory.w2w_w2w,
   wordsTheory.WORD_ALL_BITS, LET_THM]

val write_simps =
  [sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.seqS_def,
   sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def,
   sail2_state_monadTheory.assert_expS_def, sail2_state_monadTheory.read_regS_def,
   sail2_state_monadTheory.readS_def, sail2_state_monadTheory.write_regS_def,
   sail2_state_monadTheory.updateS_def, sail2_state_monadTheory.state_result_case_def,
   pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY, pred_setTheory.BIGUNION_INSERT,
   pred_setTheory.BIGUNION_EMPTY, pred_setTheory.UNION_EMPTY, LET_THM, pairTheory.pair_case_thm]

Theorem asl_scalar_fp_write:
  state_rel s asl ∧ arm64_asl_full asl ⇒
  (∃out. seqS
    (bind (Elem_set (0w:word128) 0 64 (value:word64)) (V_set (&w2n d) 128))
    (bindS (read_regS BranchTaken_ref)
      (λtaken. if taken then returnS () else write_regS PC_ref (s.pc + 4w)))
    (fpsr_sticky bits (asl with regstate := asl.regstate with <|
       bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
       int_reg := asl.regstate.int_reg⦇"SEE" ↦ seen⦈|>)) = {(Value (),out)} ∧
    state_rel (advance (s with <|
      vregs := s.vregs⦇d ↦ w2w value⦈; fpsr := s.fpsr || bits|>)) out ∧
    arm64_asl_full out) ∧
  (∃out. seqS
    (bind (Elem_set (0w:word64) 0 64 value) (V_set (&w2n d) 64))
    (bindS (read_regS BranchTaken_ref)
      (λtaken. if taken then returnS () else write_regS PC_ref (s.pc + 4w)))
    (fpsr_sticky bits (asl with regstate := asl.regstate with <|
       bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
       int_reg := asl.regstate.int_reg⦇"SEE" ↦ seen⦈|>)) = {(Value (),out)} ∧
    state_rel (advance (s with <|
      vregs := s.vregs⦇d ↦ w2w value⦈; fpsr := s.fpsr || bits|>)) out ∧
    arm64_asl_full out)
Proof
  strip_tac >> conj_tac >>
  qabbrev_tac `started = fpsr_sticky bits (asl with regstate := asl.regstate with <|
    bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
    int_reg := asl.regstate.int_reg⦇"SEE" ↦ seen⦈|>)` >>
  `arm64_asl_full started` by
    (fs[Abbr `started`, fpsr_sticky_def, armv9_typesTheory.FPSR_ref_def,
        arm64_asl_full_def, arm64_asl_config_def] >>
     fs aslEvalLib.rel_simps) >>
  `w2n d < 32` by (Cases_on `d` >> fs[]) >>
  `(&w2n d:int) ≤ 31` by simp[] >>
  `(0:int) ≤ &w2n d` by simp[] >>
  asm_simp_tac (bool_ss ++ intSimps.INT_REDUCE_ss)
    (write_simps @ [armv9_p1Theory.Elem_set_def, armv9_p2Theory.V_set_def,
      wordsTheory.word_len_def, EVAL ``dimindex(:64)``, EVAL ``dimindex(:128)``,
      integerTheory.int_ge, full_vector_length, full_sve_disabled]) >>
  unabbrev_all_tac >>
  simp_tac (srw_ss()) [fpsr_sticky_def, armv9_typesTheory.FPSR_ref_def] >>
  PURE_REWRITE_TAC [armv9_p1Theory.ConstrainUnpredictableBool_def,
    armv9_p1Theory.UNKNOWN_boolean_def, undefined_overrideTheory.undefined_bool0_def] >>
  Cases_on `ARB:bool` >>
  asm_simp_tac (srw_ss() ++ intSimps.INT_REDUCE_ss)
    (write_simps @ [armv9_typesTheory.Z_ref_def, armv9_typesTheory.PC_ref_def,
      armv9_typesTheory.BranchTaken_ref_def]) >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  qpat_x_assum `arm64_asl_full (fpsr_sticky _ _)` kall_tac >>
  `LENGTH (asl.regstate.vector_32_bitvector_2048_reg "_Z") = 32` by
    fs[state_rel_def, vreg_rel_def, armv9_typesTheory.Z_ref_def] >>
  asm_simp_tac (srw_ss() ++ intSimps.INT_REDUCE_ss) vector_simps >>
  fs (listTheory.LENGTH_LUPDATE :: aslEvalLib.rel_simps) >>
  rw[aslMemLemmasTheory.vreg_index_cond, Num_ABS_31_w2n, access_list_dec_LUPDATE,
     listTheory.EL_LUPDATE, w2w_write_low64, wordsTheory.w2w_w2w, wordsTheory.WORD_ALL_BITS] >>
  fs[Num_ABS_31_w2n] >>
  asm_simp_tac bool_ss [word64_write_from_zero, word128_write64_from_zero,
                       word128_write64_zero_upper, vreg_write128, low64_word_bits] >>~-
  ([`0x9fw && _ = 0x9fw && _`],
   qpat_x_assum `0x9fw && _ = 0x9fw && _` (mp_tac o MATCH_MP fpsr_mask_or) >>
   simp[AC wordsTheory.WORD_OR_ASSOC wordsTheory.WORD_OR_COMM])
QED
