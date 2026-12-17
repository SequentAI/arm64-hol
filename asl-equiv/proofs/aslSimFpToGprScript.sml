Theory aslSimFpToGpr
Ancestors aslSimScalarFp aslFpToFixed aslFpStatus aslFpControl aslStep aslMemLemmas arm64Fp arm64Isa
Libs aslEvalLib intLib wordsLib

Triviality fp_to_gpr_status:
  fpcr && 0x07FFBF07w = 0w ⇒
  fp_status fpcr fpsr (fp_to_gpr 0w sf x) =
    SOME (fpsr || (fp_to_gpr 0w sf x).exceptions)
Proof
  strip_tac >>
  `¬(fp_to_gpr 0w sf x).force_ufc` by
    (Cases_on `sf` >> simp[fp_to_gpr_def, fp_unpack_def] >>
     Cases_on `f64_to_int roundTiesToEven x` >> simp[fp_result_def] >>
     rename1 `f64_to_int roundTiesToEven x = SOME ix` >>
     PairCases_on `ix` >> simp[] >>
     rpt (CASE_TAC >> gvs[fp_result_def])) >>
  simp[fpcr_zero_status, scalar_fp_zero_exception_mask]
QED

Triviality mask_sticky:
  ((mask:word64) && 0x9fw = mask) ⇒
  0x9fw && (mask || bits) = (0x9fw && bits) || mask ∧
  0x9fw && (bits || mask) = (0x9fw && bits) || mask
Proof
  blastLib.BBLAST_TAC
QED

Triviality to_gpr_low_word:
  (31 -- 0) (fp_to_gpr 0w F x).value = (fp_to_gpr 0w F x).value
Proof
  simp[fp_to_gpr_def, fp_unpack_def, wordsTheory.word_bit_0] >>
  rpt CASE_TAC >> simp[fp_result_def] >> blastLib.BBLAST_TAC
QED

val reset_fp_refs = [armv9_typesTheory.FPCR_ref_def, armv9_typesTheory.FPSR_ref_def,
  armv9_typesTheory.HCR_EL2_ref_def, armv9_typesTheory.ZCR_EL3_ref_def,
  armv9_typesTheory.SCR_EL3_ref_def, armv9_typesTheory.TCR_EL1_ref_def,
  armv9_typesTheory.CPACR_EL1_ref_def, armv9_typesTheory.CPTR_EL2_ref_def,
  armv9_typesTheory.CPTR_EL3_ref_def, armv9_typesTheory.SCTLR_EL1_ref_def,
  armv9_typesTheory.MPAM3_EL3_ref_def, armv9_typesTheory.MPAM2_EL2_ref_def]
val fp_refs = reset_fp_refs @ type_rws ``:FPCR_Type`` @ type_rws ``:FPSR_Type``

val fixed_cmp = aslEvalLib.exec_cmp_with [``armv9_p4$FPToFixed``] I
val fixed_step = Lib.with_flag (aslEvalLib.exec_compset, fixed_cmp) aslEvalLib.EXEC_STEP_TAC

Theorem asl_sim_fp_to_gpr:
  asl_sim_full (ScalarFpToGpr sf d n)
Proof
  simp_tac bool_ss [asl_sim_full_def] >> rpt strip_tac >>
  drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch_full >>
  imp_res_tac fpcr_zero_of_full >>
  imp_res_tac state_rel_vreg64 >>
  imp_res_tac fpcr_zero_semantics >>~-
  ([`ExecuteA64 _`],
   Cases_on `sf` >>
   gvs[encode_def, flag_field_def, reg_fields_def, insert_field_def,
       execute_with_def, fp_to_gpr_status, functional_storage_def] >>
   qpat_x_assum `_ = fetch _ _` (assume_tac o SYM) >>
   fixed_step >> fixed_step >> fixed_step >> fixed_step >>
   fixed_step >> fixed_step >> fixed_step >> fixed_step >>
   fixed_step >> fixed_step >> fixed_step >> fixed_step >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   fixed_step >> fixed_step >> fixed_step >> fixed_step >>
   fixed_step >> fixed_step >> fixed_step >> fixed_step >>
   fixed_step >> fixed_step >> fixed_step >> fixed_step >>
   qmatch_goalsub_abbrev_tac `FPToFixed _ _ _ _ _ _ seen` >>
   `HaveAltFP () seen = {(Value F,seen)}` by
     (unabbrev_all_tac >> aslEvalLib.EXEC_LHS_STEP_TAC >>
      fs[arm64_asl_full_def, armv9_typesTheory.FeatureImpl_ref_def, asl_features_v94_eq] >>
      EVAL_TAC) >>
   `HaveAArch64 () seen = {(Value T,seen)}` by
     (unabbrev_all_tac >> aslEvalLib.EXEC_LHS_STEP_TAC >>
      fs[arm64_asl_full_def, armv9_typesTheory.FeatureImpl_ref_def, asl_features_v94_eq] >>
      EVAL_TAC) >>
   `(PSTATE_ref.read_from seen.regstate).ProcState_nRW = 0w` by
     fs[Abbr `seen`, arm64_asl_full_def, arm64_asl_config_def, armv9_typesTheory.PSTATE_ref_def] >>
   qpat_assum `0x07FFBF07w && s.fpcr = 0w`
     (PURE_ONCE_REWRITE_TAC o single o ONCE_REWRITE_RULE [wordsTheory.WORD_AND_COMM]) >>
   asm_simp_tac bool_ss [fp_to_fixed32, fp_to_fixed64, fpsr_sticky_return] >>
   unabbrev_all_tac >>
   simp_tac bool_ss [fpsr_sticky_def] >>
   Cases_on `d = 31w` >>
   fixed_step >> fixed_step >> fixed_step >> fixed_step >>
   fixed_step >> fixed_step >> fixed_step >> fixed_step >>
   fixed_step >> fixed_step >> fixed_step >> fixed_step >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   qpat_x_assum `state_rel s asl`
     (strip_assume_tac o SIMP_RULE (srw_ss()) (LET_THM :: fp_refs @ aslEvalLib.rel_simps)) >>
   qpat_x_assum `arm64_asl_full asl`
     (strip_assume_tac o SIMP_RULE (srw_ss()) (LET_THM :: fp_refs @ aslEvalLib.rel_simps)) >>
   PURE_REWRITE_TAC [state_rel_def, arm64_asl_full_def, arm64_asl_config_def] >>
   PURE_REWRITE_TAC (LET_THM :: aslEvalLib.rel_simps) >>
   simp_tac (srw_ss()) (fp_refs @ [combinTheory.APPLY_UPDATE_THM,
     ASCIInumbersTheory.toString_inj, wordsTheory.w2n_11, set_gpr_def, functional_storage_def,
     wordsTheory.w2w_w2w]) >>
   rpt conj_tac >>
   asm_simp_tac (srw_ss()) [mask_sticky, scalar_fp_zero_exception_mask] >>
   gen_tac >> strip_tac >>
   rename1 `k < 31` >>
   `k < 32` by decide_tac >>
   `w2n (n2w k : word5) = k` by
     asm_simp_tac arith_ss [wordsTheory.w2n_n2w, EVAL ``dimword(:5)``, arithmeticTheory.LESS_MOD] >>
   `(d = n2w k) ⇔ (w2n d = k)` by
     (PURE_ONCE_REWRITE_TAC [GSYM wordsTheory.w2n_11] >> asm_rewrite_tac[]) >>
   asm_rewrite_tac [combinTheory.APPLY_UPDATE_THM, to_gpr_low_word])
QED
