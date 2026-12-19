(* The Armv9.4-A simulation of scalar arithmetic and logical instructions. *)
Theory aslSimAlu
Ancestors aslStep aslLemmas arm64Isa
Libs aslEvalLib

Theorem asl_sim_add_imm_both:
  asl_sim_both (AddImm sf sub setflags shift d n imm)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `sf` >> Cases_on `sub` >> Cases_on `setflags` >> Cases_on `shift` >>
  Cases_on `d = 31w` >> Cases_on `n = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[arm64IsaTheory.encode_def, arm64IsaTheory.flag_field_def,
       arm64IsaTheory.reg_fields_def, arm64IsaTheory.insert_field_def,
       arm64IsaTheory.execute_with_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (arm64IsaTheory.write_arith_def :: arm64IsaTheory.arm_add_with_carry_def :: aslEvalLib.rel_simps))
QED

Theorem asl_sim_select_both[local]:
  asl_sim_both (Select sf opc d n m cond)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `sf` >> wordsLib.Cases_on_word_value `opc` >>
  Cases_on `condition_holds cond s.nzcv` >> Cases_on `d = 31w` >>
  Cases_on `n = 31w` >> Cases_on `m = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[encode_def, flag_field_def, reg_fields_def, insert_field_def, execute_with_def,
       wordsTheory.word_bit_n2w] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   ASM_SIMP_TAC bool_ss [condition_holds_flags] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (gpr_def :: lane_def :: aslEvalLib.rel_simps) >>
   rpt strip_tac >> IF_CASES_TAC >> gvs[] >>
   simp[wordsTheory.WORD_NOT, wordsTheory.WORD_SUB_ADD, wordsTheory.w2w_w2w, EVAL ``i2w 1 : word32``,
        EVAL ``i2w 1 : word64``] >>
   blastLib.BBLAST_TAC)
QED

Theorem asl_sim_add_shift_both[local]:
  asl_sim_both (AddShift sf sub setflags shift d n m amount)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `sf` >> Cases_on `sub` >> Cases_on `setflags` >>
  wordsLib.Cases_on_word_value `shift` >>
  Cases_on `d = 31w` >> Cases_on `n = 31w` >> Cases_on `m = 31w` >>~-
  ([`ExecuteA64 _`],
   qpat_x_assum `encode _ = _` mp_tac >>
   simp[encode_def, flag_field_def, reg_fields_def, insert_field_def] >>
   strip_tac >> fs[execute_with_def] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   ASM_SIMP_TAC bool_ss [word1_flag, amount_top_bit] >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (write_arith_def :: arm_add_with_carry_def :: shift_reg32 :: gpr_def ::
        word1_flag :: EVAL ``(-1w : word64)`` :: EVAL ``(-1w : word32)`` ::
        aslEvalLib.rel_simps) >>
   gvs[shift_reg_def, lane_def, signed_lane_def,
       EVAL ``(-1w : word64)``, EVAL ``(-1w : word32)``])
QED

Theorem asl_sim_alu_cases_both:
  asl_sim_both (Select sf opc d n m cond) ∧
  asl_sim_both (AddShift sf sub setflags shift d n m amount)
Proof
  simp[asl_sim_select_both, asl_sim_add_shift_both]
QED

Theorem asl_sim_alu_cases = aslEvalLib.pilot_simulation asl_sim_alu_cases_both
