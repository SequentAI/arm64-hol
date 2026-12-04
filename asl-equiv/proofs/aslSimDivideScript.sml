(* The Armv9.4-A simulation of integer division. *)
Theory aslSimDivide
Ancestors aslStep arm64Isa integer_word
Libs aslEvalLib

Theorem zero_word32[local]:
  ((w2w (x:word32) : word64) = 0w) ⇔ x = 0w
Proof
  blastLib.BBLAST_TAC
QED

Theorem divide_word32[local]:
  y ≠ 0w ⇒ (w2w (x // y : word32) : word64) = w2w x // w2w y
Proof
  strip_tac >>
  `0 < w2n y` by gvs[GSYM arithmeticTheory.NOT_ZERO_LT_ZERO, wordsTheory.w2n_eq_0] >>
  `w2n (x : word32) DIV w2n (y : word32) ≤ w2n x` by simp[arithmeticTheory.DIV_LESS_EQ] >>
  `w2n x DIV w2n y < dimword(:32)`
    by metis_tac[wordsTheory.w2n_lt, arithmeticTheory.LESS_EQ_LESS_TRANS] >>
  `dimword(:32) < dimword(:64)` by EVAL_TAC >>
  `w2n x DIV w2n y < dimword(:64) ∧ w2n x < dimword(:64) ∧ w2n y < dimword(:64)`
    by metis_tac[wordsTheory.w2n_lt, arithmeticTheory.LESS_TRANS] >>
  gvs[wordsTheory.word_div_def, wordsTheory.w2w_def, wordsTheory.w2n_n2w,
      arithmeticTheory.LESS_MOD]
QED

Theorem asl_sim_divide_both:
  asl_sim_both (Divide sf signed d n m)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `lane sf (gpr functional_storage s m) = 0w` >>
  Cases_on `sf` >> Cases_on `signed` >> Cases_on `d = 31w` >>
  Cases_on `n = 31w` >> Cases_on `m = 31w` >>~-
  ([`DecodeA64 _ _`],
   gvs[encode_def, flag_field_def, reg_fields_def, insert_field_def, execute_with_def,
       lane_def, gpr_def, functional_storage_def, zero_word32] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   ASM_SIMP_TAC bool_ss [low_word32, wordsTheory.EXTRACT_ALL_BITS,
      EVAL ``dimindex(:64) - 1 ≤ 63``, w2i_eq_0, wordsTheory.w2n_eq_0] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (zero_word32 :: i2w_0 :: wordsTheory.w2w_0 :: aslEvalLib.rel_simps) >>
   rpt strip_tac >> IF_CASES_TAC >> gvs[i2w_pos, integerTheory.INT_QUOT, word_quot,
       w2i_eq_0, word_0_w2i, integerTheory.INT_QUOT_0, wordsTheory.WORD_ALL_BITS,
       wordsTheory.word_div_def, GSYM divide_word32, wordsTheory.w2w_w2w, wordsTheory.w2n_eq_0])
QED

Theorem asl_sim_divide = aslEvalLib.pilot_simulation asl_sim_divide_both
