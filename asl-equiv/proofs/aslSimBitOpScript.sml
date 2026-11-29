(* The Armv9.4-A simulation of scalar bit operations. *)
Theory aslSimBitOp
Ancestors aslStep aslLemmas arm64Isa arm64Simd
Libs aslEvalLib

Theorem leading_zeros_bound[local]:
  leading_zeros k x ≤ k
Proof
  Induct_on `k` >> simp[leading_zeros_def] >> TRY IF_CASES_TAC >> simp[]
QED

Theorem leading_zeros_low32[local]:
  k ≤ 32 ⇒ leading_zeros k (w2w (w2w (x : word64) : word32)) = leading_zeros k x
Proof
  Induct_on `k` >> simp[leading_zeros_def] >> strip_tac >>
  `k < 32 ∧ k < 64` by decide_tac >>
  `word_bit k (w2w (w2w x : word32) : word64) = word_bit k x`
    by (asm_simp_tac (srw_ss() ++ wordsLib.SIZES_ss) [wordsTheory.word_bit_def, wordsTheory.w2w]) >>
  Cases_on `word_bit k x` >> gvs[]
QED

Theorem count_result32[local]:
  (w2w (n2w (leading_zeros 32 (x : word64)) : word32) : word64) =
  n2w (leading_zeros 32 x)
Proof
  `leading_zeros 32 x < dimword(:32)` by
    (irule arithmeticTheory.LESS_EQ_LESS_TRANS >> qexists_tac `32` >>
     simp[leading_zeros_bound, EVAL ``dimword(:32)``]) >>
  gvs[wordsTheory.w2w_def, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD]
QED

Theorem asl_sim_clz:
  asl_sim (BitOp sf Clz d n)
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_decode >> disch_then SUBST1_TAC >>
  imp_res_tac state_rel_gpr >>
  Cases_on `sf` >> Cases_on `d = 31w` >> Cases_on `n = 31w` >>~-
  ([`DecodeA64 _ _`],
   gvs[encode_def, bit_op_base_def, flag_field_def, reg_fields_def, insert_field_def,
       execute_with_def] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (gpr_def :: bit_op_value_def :: lane_size_def :: aslEvalLib.rel_simps) >>
   simp[count_result32, leading_zeros_low32, integer_wordTheory.i2w_pos])
QED
