(* The Armv9.4-A simulation of register-controlled shifts. *)
Theory aslSimShift
Ancestors aslStep arm64Isa bitstring
Libs aslEvalLib intLib

Theorem shift_reg32[local]:
  (w2w (shift_reg F 0w k x) : word32) = (w2w x : word32) << k ∧
  (w2w (shift_reg F 1w k x) : word32) = (w2w x : word32) >>> k ∧
  (w2w (shift_reg F 2w k x) : word32) = (w2w x : word32) >> k ∧
  (w2w (shift_reg F 3w k x) : word32) =
     (w2w x : word32) >>> k || (w2w x : word32) << (32 - k)
Proof
  simp[shift_reg_def, lane_def, signed_lane_def, lane_size_def] >>
  simp[GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >>
  rpt strip_tac >>
  asm_simp_tac (std_ss ++ wordsLib.SIZES_ss ++ fcpLib.FCP_ss ++ numSimps.ARITH_ss)
    [wordsTheory.w2w, wordsTheory.sw2sw, wordsTheory.word_msb_def, wordsTheory.word_or_def,
     wordsTheory.word_lsl_def, wordsTheory.word_lsr_def, wordsTheory.word_asr_def] >>
  Cases_on `k + x' < 64` >>
  asm_simp_tac (std_ss ++ wordsLib.SIZES_ss ++ numSimps.ARITH_ss)
    [wordsTheory.w2w] >>
  Cases_on `k + x' < 32` >> fs[GSYM arithmeticTheory.NOT_LESS] >> decide_tac
QED

Theorem shift_reg32_result[local]:
  shift_reg F 0w k x = w2w ((w2w x : word32) << k) ∧
  shift_reg F 1w k x = w2w ((w2w x : word32) >>> k) ∧
  shift_reg F 2w k x = w2w ((w2w x : word32) >> k) ∧
  shift_reg F 3w k x = w2w ((w2w x : word32) >>> k || (w2w x : word32) << (32 - k))
Proof
  `∀w : word32. (w2w (w2w w : word64) : word32) = w` by (gen_tac >> blastLib.BBLAST_TAC) >>
  `∀sh. w2w (w2w (shift_reg F sh k x) : word32) = shift_reg F sh k x`
    by simp[shift_reg_def, lane_def] >>
  metis_tac[shift_reg32]
QED

Theorem shift_amount32[local]:
  w2n (w2w (x : word64) : word32) MOD 32 = w2n x MOD 32
Proof
  REWRITE_TAC[wordsTheory.w2w_def, wordsTheory.w2n_n2w] >>
  simp[SIMP_RULE (srw_ss()) [] (Q.SPECL [`134217728`, `32`] arithmeticTheory.MOD_MULT_MOD)]
QED

Theorem shift_mod[local]:
  (0 : num) < k ⇒
  Num (ABS (&n % &k)) = n MOD k ∧
  Num (ABS (&k − &n % &k)) = k − n MOD k
Proof
  strip_tac >>
  `n MOD k < k` by simp[] >>
  `(&k − &(n MOD k) : int) = &(k − n MOD k)`
    by (irule integerTheory.INT_SUB >> simp[arithmeticTheory.LESS_IMP_LESS_OR_EQ]) >>
  simp[integerTheory.INT_MOD]
QED

Theorem shift_remainder[local]:
  0 < k ⇒ (&n − &n / &k * &k : int) = &(n MOD k)
Proof
  simp[GSYM integerTheory.int_mod, integerTheory.INT_MOD]
QED

Theorem ror_nonnegative[local]:
  ROR (x : α word) (&n) = x #>> n
Proof
  `0 < dimindex(:α)` by simp[] >>
  `n MOD dimindex(:α) < dimindex(:α)` by simp[] >>
  `(&dimindex(:α) − &(n MOD dimindex(:α)) : int) = &(dimindex(:α) − n MOD dimindex(:α))`
    by (irule integerTheory.INT_SUB >> simp[arithmeticTheory.LESS_IMP_LESS_OR_EQ]) >>
  Cases_on `n = 0` >- simp[armv9_p1Theory.ROR_def, wordsTheory.SHIFT_ZERO] >>
  simp[armv9_p1Theory.ROR_def, wordsTheory.word_len_def, integerTheory.INT_MOD] >>
  simp[
       sail2_operators_mwordsTheory.or_vec_def,
       sail2_operators_mwordsTheory.shiftr_def, sail2_operators_mwordsTheory.shiftl_def,
       sail2_operatorsTheory.shiftr_mword_def, sail2_operatorsTheory.shiftl_mword_def,
       sail2_valuesTheory.nat_of_int_def, integerTheory.int_ge] >>
  simp[Once word_ror_alt, Once wordsTheory.WORD_OR_COMM]
QED

Theorem asl_sim_variable_shift:
  asl_sim (VariableShift sf shift d n m)
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_decode >> disch_then SUBST1_TAC >>
  imp_res_tac state_rel_gpr >>
  Cases_on `sf` >> wordsLib.Cases_on_word_value `shift` >>
  Cases_on `d = 31w` >> Cases_on `n = 31w` >> Cases_on `m = 31w` >>~-
  ([`DecodeA64 _ _`],
   gvs[encode_def, flag_field_def, reg_fields_def, insert_field_def, execute_with_def] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   ASM_SIMP_TAC bool_ss [shift_mod, shift_remainder, ror_nonnegative, shift_amount32,
     low_word32, wordsTheory.EXTRACT_ALL_BITS, integerTheory.INT_LE, integerTheory.int_ge,
     EVAL ``dimindex(:64) - 1 ≤ 63``, arithmeticTheory.ZERO_LESS_EQ,
     EVAL ``0 < 32 : num``, EVAL ``0 < 64 : num``] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (gpr_def :: shift_reg32 :: shift_reg32_result :: lane_size_def :: aslEvalLib.rel_simps) >>
   gvs[shift_reg_def, lane_def, signed_lane_def, lane_size_def, shift_mod, shift_amount32,
       word_ror_alt, arithmeticTheory.MOD_MOD] >>
   rpt strip_tac >> IF_CASES_TAC >> gvs[] >>
   CONV_TAC (TRY_CONV (LHS_CONV (RAND_CONV (REWR_CONV wordsTheory.WORD_OR_COMM)))) >>
   TRY (blastLib.BBLAST_TAC))
QED
