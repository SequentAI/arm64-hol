(* The Armv9.4-A simulation of conditional compare instructions. *)
Theory aslSimCompare
Ancestors aslStep arm64Isa
Libs aslEvalLib

Theorem asl_sim_cond_compare_both[local]:
  asl_sim_both (CondCompare sf sub imm n y cond fbits)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_all asl_next_fetch, drule_all asl_next_fetch_full] >> disch_then SUBST1_TAC >>
  imp_res_tac state_rel_gpr >>
  Cases_on `sf` >> Cases_on `sub` >> Cases_on `imm` >>
  Cases_on `condition_holds cond s.nzcv` >>
  Cases_on `n = 31w` >> Cases_on `y = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[encode_def, flag_field_def, insert_field_def, execute_with_def] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   ASM_SIMP_TAC bool_ss [condition_holds_flags] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (gpr_def :: write_arith_def :: arm_add_with_carry_def ::
        word1_flag :: EVAL ``(-1w : word64)`` :: EVAL ``(-1w : word32)`` ::
        aslEvalLib.rel_simps) >>
   gvs[wordsTheory.w2w_w2w, wordsTheory.WORD_ALL_BITS] >>
   blastLib.BBLAST_TAC)
QED

Theorem asl_sim_compare_cases_both:
  asl_sim_both (CondCompare sf sub imm n y cond fbits)
Proof
  simp[asl_sim_cond_compare_both]
QED

Theorem asl_sim_compare_cases = aslEvalLib.pilot_simulation asl_sim_compare_cases_both
