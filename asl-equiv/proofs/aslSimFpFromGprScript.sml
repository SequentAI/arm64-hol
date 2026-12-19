Theory aslSimFpFromGpr
Ancestors aslSimFpWrite aslSimScalarFp aslSimSimdVec aslFpFromFixed aslFpStatus aslFpControl aslFpConvertDecode aslCompleteFpsimdDecode aslStep aslMemLemmas arm64Fp arm64Isa
Libs aslSimFpWriteLib aslEvalLib intLib wordsLib

Triviality fp_from_gpr_status:
  fpcr && 0x07FFBF07w = 0w ⇒
  fp_status fpcr fpsr (fp_from_gpr 0w sf unsigned x) =
    SOME (fpsr || (fp_from_gpr 0w sf unsigned x).exceptions)
Proof
  strip_tac >>
  `¬(fp_from_gpr 0w sf unsigned x).force_ufc` by
    (simp_tac bool_ss [fp_from_gpr_def, LET_THM] >>
     pairarg_tac >> simp[fp_result_def]) >>
  simp[fpcr_zero_status, scalar_fp_zero_exception_mask]
QED

Triviality fixed_to_fp64_gpr:
  HaveAltFP () a = {(Value F,a)} ∧ HaveAArch64 () a = {(Value T,a)} ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ⇒
  (FixedToFP (x:word64) 0 unsigned <|FPCRType_bits := 0w|> FPRounding_TIEEVEN 64 a =
    {(Value (fp_from_gpr 0w T unsigned x).value,
      fpsr_sticky (fp_from_gpr 0w T unsigned x).exceptions a)}) ∧
  (FixedToFP (w2w x : word32) 0 unsigned <|FPCRType_bits := 0w|> FPRounding_TIEEVEN 64 a =
    {(Value (fp_from_gpr 0w F unsigned x).value,
      fpsr_sticky (fp_from_gpr 0w F unsigned x).exceptions a)})
Proof
  strip_tac >> conj_tac >>
  simp_tac bool_ss [fp_from_gpr_def, fp_rounding_def, LET_THM,
    wordsTheory.word_bit_0] >>
  pairarg_tac >> asm_simp_tac bool_ss ([fp_result_def, pairTheory.UNCURRY_DEF, combinTheory.K_THM] @ type_rws ``:word64 arm_fp_result``) >-
    (irule (SIMP_RULE bool_ss [EVAL ``dimindex(:64)``]
       (INST_TYPE [alpha |-> ``:64``] fixed_to_fp64)) >>
     asm_simp_tac bool_ss []) >>
  irule (SIMP_RULE bool_ss [EVAL ``dimindex(:32)``]
    (INST_TYPE [alpha |-> ``:32``] fixed_to_fp64)) >>
  asm_simp_tac bool_ss []
QED

val fixed_to_fp64_zero = SIMP_RULE bool_ss [wordsTheory.w2w_0]
  (Q.INST [`x` |-> `0w:word64`] fixed_to_fp64_gpr)

val fp_access = SIMP_RULE bool_ss [] (Q.INST [`scalar` |-> `T`] simd_fp_check)
val fixed_cmp = aslEvalLib.exec_cmp_with
  [``armv9_p3$FixedToFP``, ``CheckFPEnabled64``, ``FPCR_read``] I
val fixed_step = Lib.with_flag (aslEvalLib.exec_compset, fixed_cmp) aslEvalLib.EXEC_STEP_TAC

val write_step = Lib.with_flag (aslEvalLib.rounds_per_step, 1)
  (Lib.with_flag (aslEvalLib.guards_per_slice, 1) fixed_step)

val conversion_simps = [sail2_state_monadTheory.returnS_def, sail2_state_monadTheory.bindS_def,
  sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.state_result_case_def,
  pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY, pred_setTheory.UNION_EMPTY,
  pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY,
  pairTheory.pair_case_thm, LET_THM]

Theorem asl_sim_fp_from_gpr:
  asl_sim_full (ScalarFpFromGpr sf unsigned d n)
Proof
  simp_tac bool_ss [asl_sim_full_def] >> rpt strip_tac >>
  drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode_full >>
  imp_res_tac fpcr_zero_of_full >>
  imp_res_tac fpcr_zero_semantics >>~-
  ([`DecodeA64 _ _`],
   gvs[encode_def, reg_fields_def, insert_field_def, gpr_def,
       execute_with_def, fp_from_gpr_status, functional_storage_def] >>
   qpat_x_assum `_ = fetch _ _` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
   qmatch_goalsub_abbrev_tac `DecodeA64 _ opc` >>
   `((27 >< 25) opc : word3) = 7w` by
     (unabbrev_all_tac >> Cases_on `sf` >> Cases_on `unsigned` >>
      simp_tac bool_ss [flag_field_def] >>
      CONV_TAC aslEvalLib.FIELDS_CONV >> REFL_TAC) >>
   asm_simp_tac bool_ss [asl_dispatch_fpsimd] >>
   `opc && 0x7ffffc00w = (if unsigned then 0x1e630000w else 0x1e620000w)` by
     (unabbrev_all_tac >> Cases_on `sf` >> Cases_on `unsigned` >>
      PURE_REWRITE_TAC [flag_field_def] >> blastLib.BBLAST_TAC) >>
   Cases_on `sf` >> Cases_on `unsigned` >> full_simp_tac bool_ss [] >>
   PURE_REWRITE_TAC [sail2_state_monadTheory.seqS_def] >>
   PURE_ONCE_REWRITE_TAC [sail2_state_monadTheory.bindS_def] >>
   qmatch_goalsub_abbrev_tac `DecodeA64_DataProcFPSIMD _ opc entered` >>
   `SEE_ref.read_from entered.regstate = -1` by
     simp[Abbr `entered`, armv9_typesTheory.SEE_ref_def] >>
   CHANGED_TAC (asm_simp_tac bool_ss [asl_decode_scvtf, asl_decode_ucvtf]) >>
   unabbrev_all_tac >>
   simp_tac (bool_ss ++ intSimps.INT_REDUCE_ss)
     [flag_field_def, sail2_operators_mwordsTheory.slice_def,
      sail2_operators_mwordsTheory.subrange_vec_dec_def,
      sail2_valuesTheory.nat_of_int_def, integerTheory.INT_ABS_NUM, integerTheory.NUM_OF_INT,
      lemTheory.w2ui_def] >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   simp_tac (srw_ss()) [armv9_typesTheory.SEE_ref_def] >>
   PURE_ONCE_REWRITE_TAC [armv9_p26Theory.decode_scvtf_float_int_aarch64_instrs_float_convert_int_def,
     armv9_p26Theory.decode_ucvtf_float_int_aarch64_instrs_float_convert_int_def] >>
   CONV_TAC (DEPTH_CONV wordsLib.WORD_GROUND_CONV) >>
   write_step >> write_step >> write_step >> write_step >>
   write_step >> write_step >> write_step >> write_step >>
   write_step >> write_step >> write_step >> write_step >>
   write_step >> write_step >> write_step >> write_step >>
   write_step >> write_step >> write_step >> write_step >>
   asm_simp_tac bool_ss (fp_access :: fpcr_read :: update_lambda :: conversion_simps) >>
   `(&w2n n:int) = 31 ⇔ n = 31w` by
     (simp_tac bool_ss [integerTheory.INT_INJ] >>
      ACCEPT_TAC (GSYM (SIMP_RULE bool_ss [EVAL ``31 < (32:num)``]
        (Q.INST [`w` |-> `n:word5`, `k` |-> `31:num`] word5_eq_n2w)))) >>
   Cases_on `n = 31w` >> imp_res_tac state_rel_gpr >>
   asm_simp_tac bool_ss [gpr_def] >>
   write_step >> write_step >> write_step >> write_step >>
   write_step >> write_step >> write_step >> write_step >>
   write_step >> write_step >> write_step >> write_step >>
   write_step >> write_step >> write_step >> write_step >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   qmatch_goalsub_abbrev_tac `CheckFPEnabled64 () entered` >>
   `CheckFPEnabled64 () entered = {(Value (),entered)}` by
     (unabbrev_all_tac >>
      CONV_TAC (DEPTH_CONV ETA_CONV) >>
      simp_tac (srw_ss()) [combinTheory.UPDATE_EQ] >>
      irule fp_access >> asm_rewrite_tac[]) >>
   asm_simp_tac bool_ss (fpcr_read :: conversion_simps) >>
   qabbrev_tac `cr = <|FPCRType_bits :=
      (FPCR_ref.read_from entered.regstate).FPCR_Type_bits && 0x07FFBF07w|>` >>
   `HaveSME () entered = {(Value F,entered)}` by
     (unabbrev_all_tac >> aslEvalLib.EXEC_LHS_STEP_TAC >>
      fs[arm64_asl_full_def, armv9_typesTheory.FeatureImpl_ref_def, asl_features_v94_eq] >>
      EVAL_TAC) >>
   `HaveAltFP () entered = {(Value F,entered)}` by
     (unabbrev_all_tac >> aslEvalLib.EXEC_LHS_STEP_TAC >>
      fs[arm64_asl_full_def, armv9_typesTheory.FeatureImpl_ref_def, asl_features_v94_eq] >>
      EVAL_TAC) >>
   `IsMerging cr entered = {(Value F,entered)}` by
     asm_simp_tac bool_ss
       (armv9_p3Theory.IsMerging_def :: sail2_monadic_combinatorsTheory.and_boolM_def ::
        conversion_simps) >>
   asm_simp_tac (bool_ss ++ intSimps.INT_REDUCE_ss) conversion_simps >>
   unabbrev_all_tac >>
   write_step >> write_step >> write_step >> write_step >>
   write_step >> write_step >> write_step >> write_step >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   qmatch_goalsub_abbrev_tac `FixedToFP _ _ _ _ _ _ seen` >>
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
   PURE_REWRITE_TAC [aslLemmasTheory.low_word32] >>
   asm_simp_tac bool_ss [fixed_to_fp64_gpr, fixed_to_fp64_zero, fpsr_sticky_return] >>
   unabbrev_all_tac >>
   aslSimFpWriteLib.ASL_SCALAR_FP_WRITE_TAC)
QED
