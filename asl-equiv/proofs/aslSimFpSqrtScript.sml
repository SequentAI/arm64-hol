Theory aslSimFpSqrt
Ancestors aslSimScalarFp aslFpSqrt aslFpStatus aslFpControl aslStep aslMemLemmas arm64Fp arm64Isa
Libs aslEvalLib intLib wordsLib

Triviality fp_sqrt_status:
  fpcr && 0x07FFBF07w = 0w ⇒
  fp_status fpcr fpsr (fp_sqrt 0w x) = SOME (fpsr || (fp_sqrt 0w x).exceptions)
Proof
  strip_tac >>
  `¬(fp_sqrt 0w x).force_ufc` by
    (simp[fp_sqrt_def, fp_unpack_def, fp_nan_result_def, fp_result_def] >>
     rpt CASE_TAC >> simp[fp_result_def] >> pairarg_tac >> simp[fp_result_def]) >>
  simp[fpcr_zero_status, REWRITE_RULE [fp_unary_def, TypeBase.case_def_of ``:arm_fp_unary``]
    (Q.INST [`opu` |-> `Fsqrt`] (List.hd (CONJUNCTS scalar_fp_zero_exception_mask)))]
QED

val sqrt_cmp = aslEvalLib.exec_cmp_with [``armv9_p4$FPSqrt``] I
val sqrt_step = Lib.with_flag (aslEvalLib.exec_compset, sqrt_cmp) aslEvalLib.EXEC_STEP_TAC

Theorem asl_sim_fp_sqrt:
  asl_sim_full (ScalarFpUnary Fsqrt d n)
Proof
  simp_tac bool_ss [asl_sim_full_def] >> rpt strip_tac >>
  drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch_full >>
  imp_res_tac fpcr_zero_of_full >>
  imp_res_tac fpcr_zero_semantics >>~-
  ([`ExecuteA64 _`],
   `fp_sqrt s.fpcr = fp_sqrt 0w` by
     (qpat_assum `fp_unary s.fpcr = fp_unary 0w` (mp_tac o (fn th => AP_THM th ``Fsqrt``)) >>
      simp[combinTheory.o_DEF, FUN_EQ_THM, fp_unary_def]) >>
   imp_res_tac state_rel_vreg64 >>
   gvs[encode_def, fp_unary_base_def, flag_field_def, reg_fields_def, insert_field_def,
       execute_with_def, fp_unary_def, fp_sqrt_status, functional_storage_def] >>
   qpat_x_assum `_ = fetch _ _` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
   sqrt_step >> sqrt_step >> sqrt_step >> sqrt_step >>
   sqrt_step >> sqrt_step >> sqrt_step >> sqrt_step >>
   sqrt_step >> sqrt_step >> sqrt_step >> sqrt_step >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   sqrt_step >> sqrt_step >> sqrt_step >> sqrt_step >>
   sqrt_step >> sqrt_step >> sqrt_step >> sqrt_step >>
   sqrt_step >> sqrt_step >> sqrt_step >> sqrt_step >>
   qmatch_goalsub_abbrev_tac `FPSqrt _ _ seen` >>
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
   asm_simp_tac bool_ss [fp_sqrt64, fpsr_sticky_return] >>
   unabbrev_all_tac >>
   simp_tac bool_ss [fpsr_sticky_def, wordsTheory.EXTRACT_ALL_BITS] >>
   sqrt_step >> sqrt_step >> sqrt_step >> sqrt_step >>
   sqrt_step >> sqrt_step >> sqrt_step >> sqrt_step >>
   sqrt_step >> sqrt_step >> sqrt_step >> sqrt_step >>
   Cases_on `ARB:bool` >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   sqrt_step >> sqrt_step >> sqrt_step >> sqrt_step >>
   sqrt_step >> sqrt_step >> sqrt_step >> sqrt_step >>
   sqrt_step >> sqrt_step >> sqrt_step >> sqrt_step >>
   sqrt_step >> sqrt_step >> sqrt_step >> sqrt_step >>
   sqrt_step >> sqrt_step >> sqrt_step >> sqrt_step >>
   sqrt_step >> sqrt_step >> sqrt_step >> sqrt_step >>
   sqrt_step >> sqrt_step >> sqrt_step >> sqrt_step >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (fp_merge64_def :: listTheory.LENGTH_LUPDATE :: aslEvalLib.rel_simps) >>
   `w2n d < 32` by (Cases_on `d` >> fs[]) >>
   rw[aslMemLemmasTheory.vreg_index_cond, Num_ABS_31_w2n, access_list_dec_LUPDATE,
      listTheory.EL_LUPDATE, w2w_write_low64, wordsTheory.w2w_w2w, wordsTheory.WORD_ALL_BITS,
      mask_sticky, scalar_fp_zero_exception_mask] >>
   fs[Num_ABS_31_w2n] >>
   asm_simp_tac bool_ss [EVAL ``i2w 0 : word128``, word128_write64_from_zero,
                        vreg_write128, low64_word_bits] >>
   irule fpsr_mask_or >> asm_rewrite_tac[])
QED
