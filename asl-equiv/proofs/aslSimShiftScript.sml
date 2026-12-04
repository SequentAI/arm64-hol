(* The Armv9.4-A simulation of register-controlled shifts. *)
Theory aslSimShift
Ancestors aslStep aslLemmas arm64Isa bitstring
Libs aslEvalLib intLib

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

Theorem asl_sim_variable_shift_both:
  asl_sim_both (VariableShift sf shift d n m)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode_full] >>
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
   blastLib.BBLAST_TAC)
QED

Theorem asl_sim_variable_shift = aslEvalLib.pilot_simulation asl_sim_variable_shift_both
