(* The Armv9.4-A simulation of add and subtract with an extended register. *)
Theory aslSimExtend
Ancestors aslStep aslLemmas arm64Isa
Libs aslEvalLib intLib

Theorem extend_zero[local]:
  extend_reg ext 0w = 0w
Proof
  wordsLib.Cases_on_word_value `ext` >>
  simp[extend_reg_def, wordsTheory.w2w_0, wordsTheory.sw2sw_0]
QED

Theorem extend_low32[local]:
  (w2w (extend_reg ext (w2w (w2w (x : word64) : word32)) << w2n (k : word3)) : word32) =
  w2w (extend_reg ext x << w2n k)
Proof
  wordsLib.Cases_on_word_value `ext` >> wordsLib.Cases_on_word_value `k` >>
  simp[extend_reg_def] >> blastLib.BBLAST_TAC
QED

Theorem extend_low32_slice[local] =
  SIMP_RULE (srw_ss()) [wordsTheory.w2w_w2w] extend_low32

Theorem asl_sim_add_extend_both:
  asl_sim_both (AddExtend sf sub setflags ext d n m amount)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `sf` >> Cases_on `sub` >> Cases_on `setflags` >>
  Cases_on `d = 31w` >> Cases_on `n = 31w` >> Cases_on `m = 31w` >>
  wordsLib.Cases_on_word_value `ext` >>~-
  ([`DecodeA64 _ _`],
   gvs[encode_def, flag_field_def, reg_fields_def, insert_field_def, execute_with_def] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   ASM_REWRITE_TAC[] >>
   CONV_TAC (ONCE_DEPTH_CONV
     (fn tm => if can (match_term ``DecodeA64 _ _``) tm
               then CHANGED_CONV aslEvalLib.CEVAL tm else raise UNCHANGED)) >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   CONV_TAC aslEvalLib.LITERAL_FIELDS_CONV >>
   aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   ASM_SIMP_TAC (srw_ss()) [lemTheory.w2ui_def, integerTheory.int_gt, integerTheory.INT_LE,
                          integerTheory.INT_LT, GSYM arithmeticTheory.NOT_LESS] >>
   CONV_TAC (BINDER_CONV (LAND_CONV (LAND_CONV aslEvalLib.EXEC))) >>
   ASM_SIMP_TAC (srw_ss()) [integerTheory.INT_LE, GSYM arithmeticTheory.NOT_LESS] >>
   CONV_TAC (BINDER_CONV (LAND_CONV (LAND_CONV aslEvalLib.EXEC))) >>
   `0 ≤ (&w2n amount : int) ∧ &w2n amount ≤ 4`
     by asm_simp_tac (srw_ss()) [integerTheory.INT_LE, GSYM arithmeticTheory.NOT_LESS] >>
   ASM_REWRITE_TAC[extend_reg_word64, extend_reg_word32] >>
   ASM_SIMP_TAC (srw_ss()) [integerTheory.INT_LE, integerTheory.INT_LT,
                            GSYM arithmeticTheory.NOT_LESS] >>
   CONV_TAC (BINDER_CONV (LAND_CONV (LAND_CONV aslEvalLib.EXEC))) >>
   ASM_SIMP_TAC (srw_ss()) [integerTheory.INT_LE, integerTheory.INT_LT,
                            GSYM arithmeticTheory.NOT_LESS] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   ASM_SIMP_TAC bool_ss [integerTheory.INT_LE, GSYM arithmeticTheory.NOT_LESS] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   irule_at (Pos hd) EQ_REFL >>
   simp[write_arith_def, gpr_def, extend_zero, arm_add_with_carry_def,
        lane_def, extend_low32, pairTheory.ELIM_UNCURRY] >>
   (reverse conj_tac >- gvs aslEvalLib.rel_simps) >>
   gvs aslEvalLib.rel_simps >>
   rpt strip_tac >> TRY IF_CASES_TAC >> gvs[] >>
   simp[combinTheory.APPLY_UPDATE_THM, word5_eq_n2w,
        integer_wordTheory.i2w_pos, wordsTheory.w2w_w2w,
        EVAL ``(-1w : word32)``, EVAL ``(-1w : word64)``] >>
   rpt IF_CASES_TAC >> gvs[word5_eq_n2w, extend_low32_slice])
QED

Theorem asl_sim_add_extend = aslEvalLib.pilot_simulation asl_sim_add_extend_both
