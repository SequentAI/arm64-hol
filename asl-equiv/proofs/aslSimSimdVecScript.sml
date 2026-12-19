Theory aslSimSimdVec
Ancestors aslLemmas aslSimCryptoLemmas aslMemLemmas arm64Isa arm64Asl integer_word
Libs aslSimCryptoLib wordsLib intLib

open aslSimCryptoLib

Theorem copy_elem_indices[local]:
  0 < width ⇒
  nat_of_int (&k * &width + &width - 1) = k * width + width - 1 ∧
  nat_of_int (&k * &width) = k * width
Proof
  PURE_REWRITE_TAC [integerTheory.INT_OF_NUM_ADD, integerTheory.INT_OF_NUM_MUL] >>
  strip_tac >>
  Cases_on `k * width + width` >>
  gvs[integerTheory.INT, intLib.ARITH_PROVE ``(x:int) + 1 - 1 = x``,
      sail2_valuesTheory.nat_of_int_def, integerTheory.INT_NOT_LT, integerTheory.INT_POS]
QED

Theorem copy_elem_bound[local]:
  (k + 1) * width ≤ len ⇒
  (&k : int) ≥ 0 ∧ ((&k : int) + 1) * &width ≤ &len
Proof
  PURE_REWRITE_TAC [GSYM integerTheory.INT, integerTheory.INT_OF_NUM_MUL,
                    integerTheory.INT_GE, integerTheory.INT_LE, integerTheory.INT_POS] >>
  simp[arithmeticTheory.ADD1]
QED

Theorem simd_elem_read:
  (k + 1) * dimindex(:α) ≤ dimindex(:β) ⇒
  (Elem_read (v:β word) (&k) (&dimindex(:α)) :
      (regstate, α word, exception) monadS) =
  returnS (((k * dimindex(:α) + dimindex(:α) - 1) ><
            (k * dimindex(:α))) v)
Proof
  strip_tac >>
  drule copy_elem_bound >> strip_tac >>
  asm_simp_tac bool_ss
    [armv9_p1Theory.Elem_read_def, sail2_concurrency_interfaceTheory.bind_def,
     sail2_state_monadTheory.assert_expS_def, wordsTheory.word_len_def, bind_return_fail,
     sail2_operators_mwordsTheory.subrange_vec_dec_def, copy_elem_indices, fcpTheory.DIMINDEX_GT_0]
QED

Theorem simd_elem_set:
  (k + 1) * dimindex(:α) ≤ dimindex(:β) ⇒
  Elem_set (old:β word) (&k) (&dimindex(:α)) (v:α word) =
  returnS (bit_field_insert (k * dimindex(:α) + dimindex(:α) - 1)
                           (k * dimindex(:α)) v old)
Proof
  strip_tac >>
  drule copy_elem_bound >> strip_tac >>
  asm_simp_tac bool_ss
    [armv9_p1Theory.Elem_set_def, LET_THM, sail2_concurrency_interfaceTheory.bind_def,
     sail2_state_monadTheory.assert_expS_def, wordsTheory.word_len_def, bind_return_fail] >>
  simp_tac bool_ss [sail2_operators_mwordsTheory.update_subrange_vec_dec_def,
                   integerTheory.INT_RDISTRIB, integerTheory.INT_MUL_LID,
                   copy_elem_indices, fcpTheory.DIMINDEX_GT_0, wordsTheory.bit_field_insert_def]
QED

Theorem copy_read_zreg[local]:
  h < 128 ⇒ ((h >< l) (z:2048 word):α word) =
    (h >< l) ((127 >< 0) z:word128)
Proof
  strip_tac >>
  simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss)
    [wordsTheory.WORD_EXTRACT_COMP_THM, arithmeticTheory.ADD_0] >>
  simp[arithmeticTheory.MIN_DEF] >>
  IF_CASES_TAC >> simp[] >>
  `h = 127` by decide_tac >> simp[]
QED

val copy_zreg_slices =
  List.concat (map (fn bits =>
    List.tabulate (128 div bits, fn k =>
      let
        val lo = numSyntax.term_of_int (k * bits)
        val hi = numSyntax.term_of_int (k * bits + bits - 1)
        val rule = INST [``h:num`` |-> hi, ``l:num`` |-> lo] copy_read_zreg
      in
        MP rule (EQT_ELIM (EVAL (lhand (concl rule))))
      end)) [8, 16, 32, 64, 128])

Theorem copy_write_widths[local]:
  (w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 ∨ w = 128) ⇒
  ((&w:int) = 8 ∨ (&w:int) = 16 ∨ (&w:int) = 32 ∨ (&w:int) = 64 ∨ (&w:int) = 128)
Proof
  strip_tac >> simp[]
QED

val copy_sub_one = SIMP_RULE (bool_ss ++ wordsLib.WORD_GROUND_ss) []
  (ISPECL [``m:2048 word``, ``1w:2048 word``] integer_wordTheory.word_sub_i2w_w2n)

fun SIMD_STEP_TAC g = Lib.with_flag (aslEvalLib.rounds_per_step, 2) STEP_TAC g

Theorem copy_shift_bit[local]:
  i < dimindex(:α) ⇒
  (((v:α word) << k) ' i ⇔ k ≤ i ∧ v ' (i - k))
Proof
  simp_tac (bool_ss ++ fcpLib.FCP_ss) [wordsTheory.word_lsl_def]
QED

Theorem simd_v_write:
  state_rel s asl ∧ (arm64_asl_ok asl ∨ arm64_asl_full asl) ∧
  (dimindex(:α) = 8 ∨ dimindex(:α) = 16 ∨ dimindex(:α) = 32 ∨
   dimindex(:α) = 64 ∨ dimindex(:α) = 128) ⇒
  ∃next. seqS (V_set (&w2n (d:word5)) (&dimindex(:α)) (v:α word))
    (bindS (read_regS BranchTaken_ref)
      (λtaken. if taken then returnS () else write_regS PC_ref (s.pc + 4w)))
    (asl with regstate := asl.regstate with
      <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>) =
    {(Value (), next)} ∧
    state_rel (advance (s with vregs := functional_storage.put_vec d (w2w v) s.vregs)) next ∧
    (arm64_asl_ok asl ⇒ arm64_asl_ok next) ∧
    (arm64_asl_full asl ⇒ arm64_asl_full next)
Proof
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC)) >>
  drule_then assume_tac copy_write_widths >>
  `dimindex(:α) ≤ 128` by decide_tac >>
  imp_res_tac crypto_vreg_read >>
  strip_assume_tac crypto_reg_bound >>
  SIMD_STEP_TAC >> SIMD_STEP_TAC >> SIMD_STEP_TAC >> SIMD_STEP_TAC >>
  SIMD_STEP_TAC >> SIMD_STEP_TAC >> SIMD_STEP_TAC >> SIMD_STEP_TAC >>
  SIMD_STEP_TAC >> SIMD_STEP_TAC >> SIMD_STEP_TAC >> SIMD_STEP_TAC >>
  SIMD_STEP_TAC >> SIMD_STEP_TAC >> SIMD_STEP_TAC >> SIMD_STEP_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  SIMD_STEP_TAC >> SIMD_STEP_TAC >> SIMD_STEP_TAC >> SIMD_STEP_TAC >>
  SIMD_STEP_TAC >> SIMD_STEP_TAC >> SIMD_STEP_TAC >> SIMD_STEP_TAC >>
  SIMD_STEP_TAC >> SIMD_STEP_TAC >> SIMD_STEP_TAC >> SIMD_STEP_TAC >>
  SIMD_STEP_TAC >> SIMD_STEP_TAC >> SIMD_STEP_TAC >> SIMD_STEP_TAC >>
  SIMD_STEP_TAC >> SIMD_STEP_TAC >> SIMD_STEP_TAC >> SIMD_STEP_TAC >>
  SIMD_STEP_TAC >> SIMD_STEP_TAC >> SIMD_STEP_TAC >> SIMD_STEP_TAC >>
  SIMD_STEP_TAC >> SIMD_STEP_TAC >> SIMD_STEP_TAC >> SIMD_STEP_TAC >>
  SIMD_STEP_TAC >> SIMD_STEP_TAC >> SIMD_STEP_TAC >> SIMD_STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  FINISH_VREG_TAC >>
  qpat_x_assum `dimindex(:α) = 8 ∨ _` strip_assume_tac >>
  asm_simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ intReduce.INT_REDUCE_ss ++ numSimps.REDUCE_ss)
    [wordsTheory.w2w_w2w, wordsTheory.WORD_ALL_BITS,
     copy_sub_one,
     combinTheory.I_THM, integerTheory.INT_ABS_NUM, integerTheory.NUM_OF_INT] >>
  simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss)
    [GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >>
  rpt strip_tac >>
  asm_simp_tac (bool_ss ++ fcpLib.FCP_ss ++ wordsLib.SIZES_ss ++ numSimps.ARITH_ss)
    [wordsTheory.w2w, wordsTheory.word_modify_def, wordsTheory.word_and_def,
     wordsTheory.word_1comp_def, copy_shift_bit, wordsTheory.SHIFT_1_SUB_1] >>
  simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.ARITH_ss)
    [copy_shift_bit, wordsTheory.SHIFT_1_SUB_1] >>
  simp[DECIDE ``(x:num) ≤ y ⇔ x < SUC y``]
QED

fun SIMD_LHS_TAC g =
  Lib.with_flag (aslEvalLib.rounds_per_step, 2) aslEvalLib.EXEC_LHS_STEP_TAC g

Theorem simd_fp_check:
  arm64_asl_ok asl ∨ arm64_asl_full asl ⇒
  (if scalar then CheckFPEnabled64 () else CheckFPAdvSIMDEnabled64 ())
    (asl with regstate := asl.regstate with
      <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>) =
  {(Value (), asl with regstate := asl.regstate with
      <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>)}
Proof
  strip_tac >|
  [ALL_TAC,
   `((34 >< 34) (asl.regstate.bitvector_64_reg "HCR_EL2") : word1) @@
      ((27 >< 27) (asl.regstate.bitvector_64_reg "HCR_EL2") : word1) ≠ (3w:word2)`
    by (irule no_host_guard >> fs[arm64_asl_full_def, armv9_typesTheory.HCR_EL2_ref_def])] >>
  NONSECURE_VREG_TAC >>
  Cases_on `scalar` >>
  SIMD_LHS_TAC >> SIMD_LHS_TAC >> SIMD_LHS_TAC >> SIMD_LHS_TAC >>
  SIMD_LHS_TAC >> SIMD_LHS_TAC >> SIMD_LHS_TAC >> SIMD_LHS_TAC >>
  SIMD_LHS_TAC >> SIMD_LHS_TAC >> SIMD_LHS_TAC >> SIMD_LHS_TAC >>
  SIMD_LHS_TAC >> SIMD_LHS_TAC >> SIMD_LHS_TAC >> SIMD_LHS_TAC >>
  SIMD_LHS_TAC >> SIMD_LHS_TAC >> SIMD_LHS_TAC >> SIMD_LHS_TAC >>
  simp[arm64AslTheory.update_lambda]
QED

Theorem simd_v_read_int_width:
  state_rel s asl ∧ (dimindex(:α) = 8 ∨ dimindex(:α) = 16 ∨ dimindex(:α) = 32 ∨
    dimindex(:α) = 64 ∨ dimindex(:α) = 128) ⇒
  (V_read (&w2n (n:word5)) (&dimindex(:α)) :
    (regstate, α word, exception) monadS)
    (asl with regstate := asl.regstate with
      <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>) =
  {(Value (w2w (s.vregs n):α word),
    asl with regstate := asl.regstate with
      <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>)}
Proof
  strip_tac >>
  imp_res_tac crypto_vreg_read >>
  strip_assume_tac (Q.INST [`d` |-> `n`] crypto_reg_bound) >>
  SIMD_LHS_TAC >> SIMD_LHS_TAC >> SIMD_LHS_TAC >> SIMD_LHS_TAC >>
  SIMD_LHS_TAC >> SIMD_LHS_TAC >> SIMD_LHS_TAC >> SIMD_LHS_TAC >>
  SIMD_LHS_TAC >> SIMD_LHS_TAC >> SIMD_LHS_TAC >> SIMD_LHS_TAC >>
  SIMD_LHS_TAC >> SIMD_LHS_TAC >> SIMD_LHS_TAC >> SIMD_LHS_TAC >>
  asm_simp_tac (bool_ss ++ intReduce.INT_REDUCE_ss ++ numSimps.REDUCE_ss ++ wordsLib.SIZES_ss)
    [vreg_index_cond, Num_ABS_31_w2n, combinTheory.I_THM, arm64AslTheory.update_lambda] >>
  PURE_ONCE_REWRITE_TAC copy_zreg_slices >>
  NORMALIZE_VREG_INDEX_TAC >>
  asm_simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss)
    [pred_setTheory.EQUAL_SING, pairTheory.PAIR_EQ, sail2_state_monadTheory.state_result_11,
     GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >>
  rpt strip_tac >>
  asm_simp_tac (bool_ss ++ fcpLib.FCP_ss ++ wordsLib.SIZES_ss ++ numSimps.ARITH_ss)
    [wordsTheory.word_extract_def, wordsTheory.word_bits_def, wordsTheory.w2w, combinTheory.o_DEF]
QED

Theorem simd_v_read_width:
  state_rel s asl ∧ (dimindex(:α) = 16 ∨ dimindex(:α) = 32 ∨
    dimindex(:α) = 64 ∨ dimindex(:α) = 128) ⇒
  (V_read (&w2n (n:word5)) (&dimindex(:α)) :
    (regstate, α word, exception) monadS)
    (asl with regstate := asl.regstate with
      <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>) =
  {(Value (w2w (s.vregs n):α word),
    asl with regstate := asl.regstate with
      <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>)}
Proof
  strip_tac >> irule simd_v_read_int_width >> simp[]
QED

Theorem simd_v_read:
  state_rel s asl ∧ (dimindex(:α) = 64 ∨ dimindex(:α) = 128) ⇒
  (V_read (&w2n (n:word5)) (&dimindex(:α)) :
    (regstate, α word, exception) monadS)
    (asl with regstate := asl.regstate with
      <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>) =
  {(Value (w2w (s.vregs n):α word),
    asl with regstate := asl.regstate with
      <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>)}
Proof
  strip_tac >> irule simd_v_read_width >> simp[]
QED

Theorem simd_vpart_read64:
  (Vpart_read (&w2n (n:word5)) (if high then 1 else 0) 64 :
     (regstate, word64, exception) monadS) =
  if high then
    bindS (V_read (&w2n n) 128) (λv:word128. returnS ((127 >< 64) v))
  else V_read (&w2n n) 64
Proof
  strip_assume_tac (Q.INST [`d` |-> `n`] crypto_reg_bound |> SIMP_RULE (srw_ss()) []) >>
  Cases_on `high` >>
  asm_simp_tac (srw_ss() ++ intReduce.INT_REDUCE_ss)
    [armv9_p4Theory.Vpart_read_def, armv9_p1Theory.id_def,
     sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.assert_expS_def,
     sail2_operators_mwordsTheory.subrange_vec_dec_def, sail2_valuesTheory.nat_of_int_def,
     integerTheory.int_ge, bind_return_fail]
QED

Theorem simd_vpart_read_scalar:
  (dimindex(:α) = 16 ∨ dimindex(:α) = 32) ⇒
  (Vpart_read (&w2n (n:word5)) 0 (&dimindex(:α)) :
    (regstate, α word, exception) monadS) = V_read (&w2n n) (&dimindex(:α))
Proof
  strip_assume_tac (Q.INST [`d` |-> `n`] crypto_reg_bound |> SIMP_RULE (srw_ss()) []) >>
  strip_tac >>
  asm_simp_tac (srw_ss() ++ intReduce.INT_REDUCE_ss)
    [armv9_p4Theory.Vpart_read_def, armv9_p1Theory.id_def,
     sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.assert_expS_def,
     integerTheory.int_ge, bind_return_fail]
QED

Theorem simd_vpart_write64:
  (Vpart_set (&w2n (d:word5)) (if high then 1 else 0) 64 (v:word64)) =
  if high then bindS (V_read (&w2n d) 64) (λlo:word64. V_set (&w2n d) 128 ((v @@ lo):word128))
  else V_set (&w2n d) 64 v
Proof
  strip_assume_tac (SIMP_RULE (srw_ss()) [] crypto_reg_bound) >>
  Cases_on `high` >>
  asm_simp_tac (srw_ss() ++ wordsLib.SIZES_ss ++ intReduce.INT_REDUCE_ss)
    [armv9_p4Theory.Vpart_set_def, armv9_p1Theory.id_def,
     sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.assert_expS_def,
     sail2_operators_mwordsTheory.subrange_vec_dec_def, sail2_valuesTheory.nat_of_int_def,
     sail2_operators_mwordsTheory.concat_vec_def, integerTheory.int_ge, bind_return_fail,
     wordsTheory.EXTRACT_ALL_BITS, wordsTheory.w2w_id, LET_THM]
QED

Theorem simd_vpart_write_scalar:
  (dimindex(:α) = 8 ∨ dimindex(:α) = 16 ∨ dimindex(:α) = 32) ⇒
  Vpart_set (&w2n (d:word5)) 0 (&dimindex(:α)) (v:α word) =
  V_set (&w2n d) (&dimindex(:α)) v
Proof
  strip_assume_tac (SIMP_RULE (srw_ss()) [] crypto_reg_bound) >>
  strip_tac >>
  asm_simp_tac (srw_ss() ++ intReduce.INT_REDUCE_ss)
    [armv9_p4Theory.Vpart_set_def, armv9_p1Theory.id_def,
     sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.assert_expS_def,
     integerTheory.int_ge, bind_return_fail]
QED

Theorem simd_fpsr_frame:
  v.FPSR_Type_bits && 0x9fw =
    (FPSR_ref.read_from asl.regstate).FPSR_Type_bits && 0x9fw ⇒
  (state_rel s (asl with regstate := FPSR_ref.write_to v asl.regstate) ⇔
   state_rel s asl)
Proof
  simp aslEvalLib.rel_simps >> strip_tac >> simp[]
QED

Theorem simd_fpsr_profiles:
  (arm64_asl_ok (asl with regstate := FPSR_ref.write_to v asl.regstate) ⇔ arm64_asl_ok asl) ∧
  (arm64_asl_full (asl with regstate := FPSR_ref.write_to v asl.regstate) ⇔ arm64_asl_full asl)
Proof
  simp aslEvalLib.rel_simps
QED

Definition simd_update_qc_def:
  simd_update_qc b (asl:regstate sequential_state) =
  if b then
    asl with regstate := FPSR_ref.write_to
      ((FPSR_ref.read_from asl.regstate) with FPSR_Type_bits :=
         update_subrange_vec_dec (FPSR_ref.read_from asl.regstate).FPSR_Type_bits 27 27 (1w:word1))
      asl.regstate
  else asl
End

Theorem simd_update_qc_eval:
  (if b then bindS (read_regS FPSR_ref)
       (λx. bindS (read_regS FPSR_ref)
         (λy. write_regS FPSR_ref
           (x with FPSR_Type_bits := update_subrange_vec_dec y.FPSR_Type_bits 27 27 (1w:word1))))
   else returnS ()) asl =
  {(Value (), simd_update_qc b asl)}
Proof
  Cases_on `b` >>
  simp[simd_update_qc_def, sail2_state_monadTheory.read_regS_def,
       sail2_state_monadTheory.write_regS_def, sail2_state_monadTheory.readS_def,
       sail2_state_monadTheory.updateS_def,
       sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def]
QED

Theorem simd_update_qc_frame:
  (state_rel s (simd_update_qc b asl) ⇔ state_rel s asl) ∧
  (arm64_asl_ok (simd_update_qc b asl) ⇔ arm64_asl_ok asl) ∧
  (arm64_asl_full (simd_update_qc b asl) ⇔ arm64_asl_full asl)
Proof
  Cases_on `b` >> simp[simd_update_qc_def, simd_fpsr_profiles] >>
  irule simd_fpsr_frame >>
  simp[sail2_operators_mwordsTheory.update_subrange_vec_dec_def,
       wordsTheory.bit_field_insert_def, EVAL ``nat_of_int 27``] >>
  blastLib.BBLAST_TAC
QED

Theorem simd_update_qc_setup:
  simd_update_qc b (asl with regstate := asl.regstate with
    <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
      int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>) =
  (simd_update_qc b asl) with regstate := (simd_update_qc b asl).regstate with
    <|bool_reg := (simd_update_qc b asl).regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
      int_reg := (simd_update_qc b asl).regstate.int_reg⦇"SEE" ↦ see⦈|>
Proof
  Cases_on `b` >> simp[simd_update_qc_def, armv9_typesTheory.FPSR_ref_def]
QED
