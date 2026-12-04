Theory aslCompleteBranchEffects
Ancestors aslLemmas armv9_p31
Libs aslEvalLib wordsLib

Definition branch_outcomes_def:
  branch_outcomes m a normal thrown ⇔
    (∀v z. (Value v,z) ∈ m a ⇒ normal v z) ∧
    (∀e z. (Ex (Throw e),z) ∈ m a ⇒ thrown e z)
End

Triviality in_branch_bind:
  (r,t) ∈ bindS m k a ⇔
  (∃v z. (Value v,z) ∈ m a ∧ (r,t) ∈ k v z) ∨
  (∃e. (Ex e,t) ∈ m a ∧ r = Ex e)
Proof
  simp[sail2_state_monadTheory.bindS_def, pred_setTheory.IN_BIGUNION_IMAGE] >>
  eq_tac >> rpt strip_tac
  >- (PairCases_on `x` >> Cases_on `x0` >> gvs[] >> metis_tac[])
  >- (qexists_tac `(Value v,z)` >> simp[]) >>
  qexists_tac `(Ex e,t)` >> simp[]
QED

Theorem branch_outcomes_bind:
  branch_outcomes (bindS m k) a normal thrown ⇔
  branch_outcomes m a (λv z. branch_outcomes (k v) z normal thrown) thrown
Proof
  simp[branch_outcomes_def, in_branch_bind] >>
  metis_tac[]
QED

Theorem branch_outcomes_primitives:
  (∀v a normal thrown. branch_outcomes (returnS v) a normal thrown ⇔ normal v a) ∧
  (∀e a normal thrown. branch_outcomes (throwS e) a normal thrown ⇔ thrown e a) ∧
  (∀msg a normal thrown. branch_outcomes (failS msg) a normal thrown ⇔ T) ∧
  (∀ref a normal thrown.
    branch_outcomes (read_regS ref) a normal thrown ⇔ normal (ref.read_from a.regstate) a) ∧
  (∀ref v a normal thrown.
    branch_outcomes (write_regS ref v) a normal thrown ⇔
    normal () (a with regstate := ref.write_to v a.regstate))
Proof
  simp[branch_outcomes_def, sail2_state_monadTheory.returnS_def,
       sail2_state_monadTheory.throwS_def, sail2_state_monadTheory.failS_def,
       sail2_state_monadTheory.read_regS_def, sail2_state_monadTheory.readS_def,
       sail2_state_monadTheory.write_regS_def, sail2_state_monadTheory.updateS_def]
QED

Theorem branch_outcomes_if:
  branch_outcomes (if guard then yes else no) a normal thrown ⇔
  if guard then branch_outcomes yes a normal thrown else branch_outcomes no a normal thrown
Proof
  Cases_on `guard` >> simp[]
QED

Theorem branch_outcomes_assert:
  branch_outcomes (assert_expS guard msg) a normal thrown ⇔
  (guard ⇒ normal () a)
Proof
  Cases_on `guard` >>
  simp[sail2_state_monadTheory.assert_expS_def, branch_outcomes_primitives]
QED

Theorem branch_read_cont:
  branch_outcomes m a (λv z. z = a) thrown ∧
  (∀v. branch_outcomes (k v) a normal thrown) ⇒
  branch_outcomes (bindS m k) a normal thrown
Proof
  simp[branch_outcomes_bind, branch_outcomes_def] >>
  metis_tac[]
QED

val outcome_simps = [branch_outcomes_bind, branch_outcomes_primitives,
  branch_outcomes_if, branch_outcomes_assert, sail2_concurrency_interfaceTheory.bind_def,
  sail2_monadic_combinatorsTheory.and_boolM_def, sail2_monadic_combinatorsTheory.or_boolM_def,
  LET_THM, pairTheory.UNCURRY]

Triviality read_secure_below_el3:
  branch_outcomes (IsSecureBelowEL3 ()) a (λv z. z = a) (λe z. F)
Proof
  simp(outcome_simps @
    [armv9_p1Theory.IsSecureBelowEL3_def, armv9_p1Theory.HaveEL_def,
     armv9_p1Theory.SCR_GEN_read_def, armv9_p1Theory.HaveAArch64_def,
     armv9_p1Theory.IsFeatureImplemented_def, undefined_overrideTheory.undefined_bitvector0_def,
     undefined_overrideTheory.internal_pick1_def]) >>
  simp outcome_simps >> simp outcome_simps
QED

Theorem read_exception_level_width:
  el ≠ EL0 ⇒
  branch_outcomes (ELUsingAArch32 el) a (λv z. ¬v ∧ z = a) (λe z. F)
Proof
  strip_tac >>
  simp_tac bool_ss
    [armv9_p1Theory.ELUsingAArch32_def, sail2_concurrency_interfaceTheory.bind_def] >>
  irule branch_read_cont >>
  simp(read_secure_below_el3 :: outcome_simps) >>
  simp(outcome_simps @
    [armv9_p1Theory.ELStateUsingAArch32_def, armv9_p1Theory.ELStateUsingAArch32K_def,
     armv9_p1Theory.HaveAArch32EL_def, undefined_overrideTheory.undefined_bool0_def,
     undefined_overrideTheory.internal_pick1_def])
QED

Theorem edscr_read_status:
  branch_outcomes (EDSCR_read ()) a
    (λd z. z = a ∧ get_EDSCR_Type_STATUS d =
                   get_EDSCR_Type_STATUS (EDSCR_ref.read_from a.regstate)) (λe z. F)
Proof
  simp(outcome_simps @ [armv9_p1Theory.EDSCR_read_def]) >>
  Cases_on `EDSCR_ref.read_from a.regstate` >>
  simp[armv9_p1Theory.get_EDSCR_Type_STATUS_def,
       sail2_operators_mwordsTheory.update_subrange_vec_dec_def,
       sail2_operators_mwordsTheory.subrange_vec_dec_def, sail2_valuesTheory.nat_of_int_def] >>
  blastLib.BBLAST_TAC
QED

val eval_lhs = aslEvalLib.exec_step_tac lhs

Theorem rme_disabled:
  a.regstate.vector_259_bool_reg "FeatureImpl" = features_of asl_profile_v94 ⇒
  HaveRME () a = {(Value F, a)}
Proof
  strip_tac >>
  rule_assum_tac (PURE_REWRITE_RULE [asl_features_v94_eq]) >>
  eval_lhs >> simp[]
QED

Theorem tme_disabled:
  a.regstate.vector_259_bool_reg "FeatureImpl" = features_of asl_profile_v94 ⇒
  HaveTME () a = {(Value F, a)}
Proof
  strip_tac >>
  rule_assum_tac (PURE_REWRITE_RULE [asl_features_v94_eq]) >>
  eval_lhs >> simp[]
QED


val read_simps = [sail2_concurrency_interfaceTheory.bind_def,
  sail2_concurrency_interfaceTheory.liftR_def,
  sail2_concurrency_interfaceTheory.try_catch_def,
  sail2_state_monadTheory.try_catchS_def,
  sail2_state_monadTheory.liftRS_def,
  sail2_state_monadTheory.bindS_def,
  sail2_state_monadTheory.returnS_def,
  sail2_state_monadTheory.assert_expS_def,
  pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY]

val current_vl_simps =
  [sail2_monadic_combinatorsTheory.and_boolM_def,
   sail2_monadic_combinatorsTheory.or_boolM_def,
   sail2_state_monadTheory.read_regS_def,
   sail2_state_monadTheory.readS_def,
   armv9_p1Theory.EL0_def, armv9_p1Theory.EL1_def,
   armv9_p1Theory.EL2_def, armv9_p1Theory.EL3_def,
   undefined_overrideTheory.undefined_int0_def]

Theorem full_is_not_host:
  arm64_asl_full a ⇒ IsInHost () a = {(Value F, a)}
Proof
  strip_tac >>
  `((34 >< 34) (a.regstate.bitvector_64_reg "HCR_EL2") : word1) = 0w` by
    (fs[arm64_asl_full_def, armv9_typesTheory.HCR_EL2_ref_def] >>
     qpat_x_assum `¬word_bit 34 _` mp_tac >> blastLib.BBLAST_TAC) >>
  `((((34 >< 34) (a.regstate.bitvector_64_reg "HCR_EL2")) : word1) @@
     (((27 >< 27) (a.regstate.bitvector_64_reg "HCR_EL2")) : word1)) ≠ (3w : word2)` by
    (asm_rewrite_tac [] >> blastLib.BBLAST_TAC) >>
  `(a.regstate.ProcState_reg "PSTATE").ProcState_EL = 0w` by
    fs[arm64_asl_full_def, arm64_asl_config_def, armv9_typesTheory.PSTATE_ref_def] >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  simp[]
QED

Theorem full_el2_enabled:
  arm64_asl_full a ⇒ EL2Enabled () a = {(Value T, a)}
Proof
  strip_tac >>
  `((0 >< 0) (a.regstate.bitvector_64_reg "SCR_EL3") : word1) = 1w` by
    (fs[arm64_asl_full_def, arm64_asl_config_def, armv9_typesTheory.SCR_EL3_ref_def] >>
     qpat_x_assum `word_bit 0 _` mp_tac >> blastLib.BBLAST_TAC) >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >>
  simp[]
QED

Triviality vector_length_loop_stops:
  whileM (128:int) (λn. returnS (n < 128)) body = returnS 128 ∧
  whileM (128:int) (λn. returnS (n > 128)) body = returnS 128
Proof
  conj_tac >> irule whileM_stopped >> simp[]
QED

Triviality sme_length_128:
  arm64_asl_full a ∧ 128 ≤ n ⇒
  ImplementedSMEVectorLength n a = {(Value 128, a)}
Proof
  strip_tac >>
  `¬(n < 128)` by simp[integerTheory.INT_NOT_LT] >>
  `int_min n 128 = 128` by simp[integerTheory.INT_MIN] >>
  `MaxImplementedSVL () a = {(Value 128, a)}` by
    (fs[arm64_asl_full_def, arm64_asl_config_def] >>
     simp[armv9_p2Theory.MaxImplementedSVL_def,
          sail2_state_monadTheory.read_regS_def,
          sail2_state_monadTheory.readS_def,
          sail2_state_monadTheory.returnS_def]) >>
  `align_int 128 128 = 128` by EVAL_TAC >>
  simp (read_simps @ [armv9_p2Theory.ImplementedSMEVectorLength_def,
                      vector_length_loop_stops, armv9_p1Theory.id_def, LET_THM])
QED

Triviality sve_length_128:
  ImplementedSVEVectorLength 128 a = {(Value 128, a)}
Proof
  `align_int 128 128 = 128` by EVAL_TAC >>
  simp (read_simps @
    [armv9_p2Theory.ImplementedSVEVectorLength_def,
     armv9_p2Theory.MaxImplementedVL_def, armv9_p1Theory.MAX_VL_def,
     IsPow2_2048, vector_length_loop_stops,
     integerTheory.INT_MIN, armv9_p1Theory.id_def,
     sail2_monadic_combinatorsTheory.and_boolM_def, LET_THM])
QED

Triviality full_streaming_vector_length:
  arm64_asl_full a ⇒ CurrentSVL_read () a = {(Value 128, a)}
Proof
  strip_tac >>
  imp_res_tac full_is_not_host >>
  imp_res_tac full_el2_enabled >>
  `(PSTATE_ref.read_from a.regstate).ProcState_EL = 0w` by
    fs[arm64_asl_full_def, arm64_asl_config_def] >>
  `HaveEL EL3` by EVAL_TAC >>
  simp (read_simps @ current_vl_simps @
    [armv9_p2Theory.CurrentSVL_read_def]) >>
  qmatch_goalsub_abbrev_tac `ImplementedSMEVectorLength n a` >>
  `128 ≤ n` by
    (simp[Abbr`n`, lemTheory.w2ui_def, integerTheory.INT_MIN_NUM] >>
     intLib.ARITH_TAC) >>
  drule_all_then (fn th => PURE_REWRITE_TAC [th]) sme_length_128 >>
  simp read_simps
QED

Triviality full_nonstreaming_vector_length:
  arm64_asl_full a ⇒ CurrentNSVL_read () a = {(Value 128, a)}
Proof
  strip_tac >>
  imp_res_tac full_is_not_host >>
  imp_res_tac full_el2_enabled >>
  `(PSTATE_ref.read_from a.regstate).ProcState_EL = 0w` by
    fs[arm64_asl_full_def, arm64_asl_config_def] >>
  `get_ZCR_EL3_Type_LEN (ZCR_EL3_ref.read_from a.regstate) = 0w` by
    fs[arm64_asl_full_def, arm64_asl_config_def, armv9_p2Theory.get_ZCR_EL3_Type_LEN_def,
       sail2_operators_mwordsTheory.subrange_vec_dec_def, sail2_valuesTheory.nat_of_int_def] >>
  `HaveEL EL3` by EVAL_TAC >>
  simp (read_simps @ current_vl_simps @
    [armv9_p2Theory.CurrentNSVL_read_def, lemTheory.w2ui_def, integerTheory.INT_MIN_NUM,
     sve_length_128])
QED

Triviality sme_unavailable:
  arm64_asl_full a ⇒ HaveSME () a = {(Value F, a)}
Proof
  strip_tac >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  fs[arm64_asl_full_def, armv9_typesTheory.FeatureImpl_ref_def] >>
  simp[asl_features_v94_eq] >> EVAL_TAC
QED

Triviality full_vector_length:
  arm64_asl_full a ⇒ CurrentVL_read () a = {(Value 128, a)}
Proof
  strip_tac >>
  simp (read_simps @ current_vl_simps @
    [armv9_p2Theory.CurrentVL_read_def, full_streaming_vector_length,
     full_nonstreaming_vector_length, sme_unavailable])
QED

Triviality sve_unavailable:
  arm64_asl_full a ⇒ HaveSVE () a = {(Value F, a)}
Proof
  strip_tac >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  fs[arm64_asl_full_def, armv9_typesTheory.FeatureImpl_ref_def] >>
  simp[asl_features_v94_eq] >> EVAL_TAC
QED

Triviality full_sve_disabled:
  arm64_asl_full a ⇒ IsSVEEnabled target a = {(Value F, a)}
Proof
  strip_tac >>
  simp (read_simps @ current_vl_simps @
    [armv9_p2Theory.IsSVEEnabled_def, sme_unavailable, sve_unavailable])
QED

Theorem full_maybe_zero_sve_uppers:
  arm64_asl_full a ⇒ MaybeZeroSVEUppers target a = {(Value (), a)}
Proof
  strip_tac >>
  Cases_on `lem$w2ui target ≤ lem$w2ui (PSTATE_ref.read_from a.regstate).ProcState_EL` >>
  simp (read_simps @ current_vl_simps @
    [armv9_p2Theory.MaybeZeroSVEUppers_def, full_streaming_vector_length,
     full_vector_length, full_sve_disabled, undefined_overrideTheory.undefined_bool0_def])
QED

Theorem reject_tstart:
  arm64_asl_full a ⇒
  IMAGE FST (decode_tstart_aarch64_instrs_system_tme_tstart rt a) =
    {Ex (Throw (Error_Undefined ()))}
Proof
  strip_tac >>
  `HaveTME () a = {(Value F, a)}` by
    (aslEvalLib.EXEC_LHS_STEP_TAC >>
     fs[arm64_asl_full_def, armv9_typesTheory.FeatureImpl_ref_def] >>
     simp[asl_features_v94_eq] >> EVAL_TAC) >>
  simp (read_simps @
    [armv9_p31Theory.decode_tstart_aarch64_instrs_system_tme_tstart_def,
     full_vector_length, sail2_state_monadTheory.throwS_def])
QED


Triviality edscr_read_unchanged_status:
  get_EDSCR_Type_STATUS
    <|EDSCR_Type_bits := update_subrange_vec_dec d.EDSCR_Type_bits 30 29 pending|> =
  get_EDSCR_Type_STATUS d
Proof
  Cases_on `d` >>
  simp[armv9_p1Theory.get_EDSCR_Type_STATUS_def,
       sail2_operators_mwordsTheory.update_subrange_vec_dec_def,
       sail2_operators_mwordsTheory.subrange_vec_dec_def,
       sail2_valuesTheory.nat_of_int_def] >>
  blastLib.BBLAST_TAC
QED

Theorem halted_status:
  Halted () a =
    {(Value (get_EDSCR_Type_STATUS (EDSCR_ref.read_from a.regstate) ≠ 1w ∧
             get_EDSCR_Type_STATUS (EDSCR_ref.read_from a.regstate) ≠ 2w),a)}
Proof
  simp[armv9_p1Theory.Halted_def, armv9_p1Theory.EDSCR_read_def,
       sail2_monadic_combinatorsTheory.or_boolM_def,
       sail2_concurrency_interfaceTheory.bind_def,
       sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.read_regS_def,
       sail2_state_monadTheory.readS_def, sail2_state_monadTheory.returnS_def,
       pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY,
       edscr_read_unchanged_status] >>
  COND_CASES_TAC >>
  simp[sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def,
       pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY,
       edscr_read_unchanged_status]
QED

Theorem halted_after_status:
  get_EDSCR_Type_STATUS (EDSCR_ref.read_from a.regstate) = DebugHalt_HaltInstruction ⇒
  Halted () a = {(Value T,a)}
Proof
  simp[halted_status, armv9_p1Theory.DebugHalt_HaltInstruction_def]
QED

val _ = aslEvalLib.exec_compset := aslEvalLib.exec_cmp_with [``Halted``] I
val status_exec = aslEvalLib.exec_step_tac (rand o hd o fst o strip_imp)

Theorem update_edscr_keeps_halted:
  a.regstate.vector_259_bool_reg "FeatureImpl" = features_of asl_profile_v94 ∧
  (a.regstate.ProcState_reg "PSTATE").ProcState_EL = 0w ∧
  (a.regstate.ProcState_reg "PSTATE").ProcState_nRW = 0w ∧
  ((0 >< 0) (a.regstate.bitvector_64_reg "SCR_EL3") : word1) = 1w ∧
  get_EDSCR_Type_STATUS (EDSCR_ref.read_from a.regstate) = DebugHalt_HaltInstruction ∧
  (r,z) ∈ UpdateEDSCRFields () a ⇒
  r = Value () ∧
  get_EDSCR_Type_STATUS (EDSCR_ref.read_from z.regstate) = DebugHalt_HaltInstruction
Proof
  strip_tac >>
  `Halted () a = {(Value T,a)}` by simp[halted_after_status] >>
  rule_assum_tac (PURE_REWRITE_RULE [asl_features_v94_eq]) >>
  qpat_x_assum `(_,_) ∈ UpdateEDSCRFields () _` mp_tac >>
  status_exec >> status_exec >> status_exec >>
  status_exec >> status_exec >> status_exec >>
  status_exec >> status_exec >> status_exec >>
  status_exec >> status_exec >> status_exec >>
  status_exec >> status_exec >> status_exec >>
  status_exec >> status_exec >> status_exec >>
  status_exec >> status_exec >> status_exec >>
  status_exec >> status_exec >> status_exec >>
  simp[] >>
  status_exec >> status_exec >> status_exec >>
  status_exec >> status_exec >> status_exec >>
  status_exec >> status_exec >> status_exec >>
  status_exec >> status_exec >> status_exec >>
  status_exec >> status_exec >> status_exec >>
  status_exec >> status_exec >> status_exec >>
  status_exec >> status_exec >> status_exec >>
  status_exec >> status_exec >> status_exec >>
  status_exec >> status_exec >> status_exec >>
  status_exec >> status_exec >> status_exec >>
  status_exec >> status_exec >> status_exec >>
  simp[armv9_typesTheory.EDSCR_ref_def, armv9_p1Theory.get_EDSCR_Type_STATUS_def,
       sail2_operators_mwordsTheory.subrange_vec_dec_def, sail2_valuesTheory.nat_of_int_def,
       armv9_p1Theory.DebugHalt_HaltInstruction_def] >>
  strip_tac >>
  gvs[combinTheory.APPLY_UPDATE_THM] >>
  qpat_x_assum `get_EDSCR_Type_STATUS _ = _` mp_tac >>
  simp[armv9_typesTheory.EDSCR_ref_def, armv9_p1Theory.get_EDSCR_Type_STATUS_def,
       sail2_operators_mwordsTheory.subrange_vec_dec_def, sail2_valuesTheory.nat_of_int_def,
       armv9_p1Theory.DebugHalt_HaltInstruction_def, wordsTheory.word_modify_def] >>
  blastLib.BBLAST_TAC
QED
