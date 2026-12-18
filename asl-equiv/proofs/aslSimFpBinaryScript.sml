Theory aslSimFpBinary
Ancestors aslSimScalarFp aslFpAdd aslFpDiv aslFpStatus aslFpControl aslCompleteFpsimdDecode aslStep aslMemLemmas arm64Fp arm64Isa
Libs aslSimFpWriteLib aslEvalLib intLib wordsLib

Triviality fp_arith_round_no_force:
  ¬(fp_arith_round 0w n d rounded).force_ufc
Proof
  Cases_on `rounded` >> simp[fp_arith_round_def, wordsTheory.word_bit_0, fp_result_def]
QED

Triviality fp_binary_status:
  fpcr && 0x07FFBF07w = 0w ⇒
  fp_status fpcr fpsr (fp_binary 0w opn x y) =
    SOME (fpsr || (fp_binary 0w opn x y).exceptions)
Proof
  strip_tac >>
  `¬(fp_binary 0w opn x y).force_ufc` by
    (Cases_on `opn` >>
     simp[fp_binary_def, fp_unpack_def, fp_add_values_def, fp_mul_values_def,
       fp_div_values_def, fp_nan_result_def, fp_result_def] >>
     rpt (CASE_TAC >> gvs[fp_result_def, fp_arith_round_no_force])) >>
  simp[fpcr_zero_status, scalar_fp_zero_exception_mask]
QED

val binary_ops = [``armv9_p3$FPAdd``, ``armv9_p4$FPSub``, ``armv9_p3$FPMul``, ``armv9_p3$FPDiv``]
val binary_cmp = aslEvalLib.exec_cmp_with binary_ops I
val binary_step = Lib.with_flag (aslEvalLib.exec_compset, binary_cmp) aslEvalLib.EXEC_STEP_TAC

fun abbreviate_binary_state (asms,g) =
  let
    val call = find_term (fn tm =>
      let val (head,args) = strip_comb tm
      in length args = 4 andalso List.exists (same_const head) binary_ops end) g
    val state = rand call
  in Q.ABBREV_TAC `seen = ^state` (asms,g) end

Theorem asl_sim_fp_binary:
  asl_sim_full (ScalarFpBinary opn d n m)
Proof
  simp_tac bool_ss [asl_sim_full_def] >> rpt strip_tac >>
  drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode_full >>
  imp_res_tac fpcr_zero_of_full >>
  imp_res_tac fpcr_zero_semantics >>~-
  ([`DecodeA64 _ _`],
   Cases_on `opn` >>
   imp_res_tac state_rel_vreg64 >>
   gvs[encode_def, fp_binary_base_def, flag_field_def, reg_fields_def, insert_field_def,
       execute_with_def, fp_binary_status, functional_storage_def] >>
   qpat_x_assum `_ = fetch _ _` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
   qmatch_goalsub_abbrev_tac `DecodeA64 _ opc` >>
   `((27 >< 25) opc : word3) = 7w` by
     (unabbrev_all_tac >> CONV_TAC aslEvalLib.FIELDS_CONV >> REFL_TAC) >>
   asm_simp_tac bool_ss [asl_dispatch_fpsimd] >>
   unabbrev_all_tac >>
   binary_step >> binary_step >> binary_step >> binary_step >>
   binary_step >> binary_step >> binary_step >> binary_step >>
   binary_step >> binary_step >> binary_step >> binary_step >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   binary_step >> binary_step >> binary_step >> binary_step >>
   binary_step >> binary_step >> binary_step >> binary_step >>
   binary_step >> binary_step >> binary_step >> binary_step >>
   abbreviate_binary_state >>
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
   asm_simp_tac bool_ss [fp_add64, fp_sub64, fp_mul64, fp_div64, fpsr_sticky_return] >>
   unabbrev_all_tac >>
   aslSimFpWriteLib.ASL_SCALAR_FP_WRITE_TAC)
QED
