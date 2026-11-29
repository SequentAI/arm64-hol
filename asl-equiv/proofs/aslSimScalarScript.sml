(* The Armv9.4-A simulation of scalar instructions. *)
Theory aslSimScalar
Ancestors aslStep arm64Isa
Libs aslEvalLib

Theorem page_mask[local]:
  (pc : word64) && ¬i2w 4095 = 0xFFFFFFFFFFFFF000w && pc
Proof
  REWRITE_TAC[integer_wordTheory.i2w_pos] >> blastLib.BBLAST_TAC
QED

Theorem asl_sim_pc_address[local]:
  asl_sim (PcAddress page d imm)
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_fetch >> disch_then SUBST1_TAC >>
  Cases_on `page` >> Cases_on `d = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[encode_def, flag_field_def, insert_field_def, execute_with_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs aslEvalLib.rel_simps >>
   rpt strip_tac >> IF_CASES_TAC >> fs[page_mask] >>
   CONV_TAC (TRY_CONV (LHS_CONV (REWR_CONV wordsTheory.WORD_ADD_COMM))) >>
   blastLib.BBLAST_TAC)
QED

Theorem extract_low32_64[local]:
  w2w ((63 >< 0) (z : 2048 word) : word64) = (31 >< 0) z : word32
Proof
  srw_tac [wordsLib.WORD_BIT_EQ_ss] []
QED

Theorem state_rel_vreg32[local]:
  state_rel s asl ⇒
  (31 >< 0) (EL (Num (ABS (31 − &w2n n)))
               (asl.regstate.vector_32_bitvector_2048_reg "_Z")) : word32 =
  w2w (s.vregs n)
Proof
  disch_then (mp_tac o Q.INST [`n` |-> `n`] o MATCH_MP state_rel_vreg64) >>
  disch_then (mp_tac o AP_TERM ``w2w : word64 -> word32``) >>
  simp[extract_low32_64] >> strip_tac >>
  srw_tac [wordsLib.WORD_BIT_EQ_ss] []
QED

Theorem asl_sim_fmov_w[local]:
  asl_sim (SimdTransfer FmovW d n)
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_fetch >> disch_then SUBST1_TAC >>
  Cases_on `d = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[encode_def, simd_transfer_base_def, reg_fields_def, insert_field_def,
       execute_with_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   imp_res_tac state_rel_vreg32 >>
   gvs (simd_extract_def :: aslEvalLib.rel_simps))
QED

Theorem toString_30[local]:
  num_to_dec_string n = "30" ⇔ n = 30
Proof
  CONV_TAC (LHS_CONV (RAND_CONV (REWR_CONV (GSYM (EVAL ``num_to_dec_string 30``))))) >>
  ACCEPT_TAC (SPECL [``n : num``, ``30 : num``] ASCIInumbersTheory.toString_inj)
QED

Theorem asl_sim_branch_imm[local]:
  asl_sim (BranchImm link imm)
Proof
  rewrite_tac[asl_sim_def] >> rpt strip_tac >>
  drule_all asl_next_fetch >> disch_then SUBST1_TAC >>
  Cases_on `link` >>~-
  ([`ExecuteA64 _`],
   gvs[encode_def, flag_field_def, insert_field_def, execute_with_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   Cases_on `n2w (l2n 2 (bitify []
     [((63 >< 0) (s.pc + sw2sw ((imm @@ (0w:2 word)) : 28 word)) :word64) ' 55])) =
     (1w : 1 word)` >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (branch_def :: aslEvalLib.rel_simps) >>
   simp[toString_30, EVAL ``i2w 4 : word64``] >>
   blastLib.BBLAST_TAC)
QED

Theorem asl_sim_scalar_cases:
  asl_sim (BranchImm link disp) ∧
  asl_sim (PcAddress page d imm) ∧
  asl_sim (SimdTransfer FmovW d n)
Proof
  simp[asl_sim_branch_imm, asl_sim_pc_address, asl_sim_fmov_w]
QED
