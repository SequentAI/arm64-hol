Theory aslCompleteBranchExceptionEntry
Ancestors aslCompleteBranchEffects aslLemmas arm64Asl armv9_p3 armv9_p2 armv9_p1
Libs wordsLib

val psr_outcomes =
  [branch_outcomes_bind, branch_outcomes_primitives, branch_outcomes_assert,
   branch_outcomes_if, sail2_concurrency_interfaceTheory.bind_def,
   sail2_monadic_combinatorsTheory.and_boolM_def,
   sail2_monadic_combinatorsTheory.or_boolM_def, LET_THM]

(* Join the read/return branches before inspecting the continuation. *)
Triviality snapshot_select:
  branch_outcomes
    (bindS (if test then bindS (read_regS ref) (λx. returnS (f x))
            else returnS w) k) a normal thrown ⇔
  branch_outcomes (k (if test then f (ref.read_from a.regstate) else w))
    a normal thrown
Proof
  Cases_on `test` >> simp psr_outcomes
QED

Triviality snapshot_a64_read:
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ⇒
  branch_outcomes (UsingAArch32 ()) a (λv z. ¬v ∧ z = a) (λe z. F)
Proof
  strip_tac >>
  simp (psr_outcomes @ [armv9_p1Theory.UsingAArch32_def,
    armv9_p1Theory.HaveAArch32_def, armv9_p1Theory.HaveAArch64_def,
    armv9_p1Theory.IsFeatureImplemented_def])
QED

Triviality entry_getpsr_effect:
  (mode = AArch64_NonDebugState ∨ mode = DebugState) ∧
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ⇒
  branch_outcomes (GetPSRFromPSTATE mode 64) a (λ(v:word64) z. z = a)
    (λe z. ¬IsSEE e ∧ ¬IsExceptionTaken e)
Proof
  rpt strip_tac >>
  simp (psr_outcomes @ [armv9_p2Theory.GetPSRFromPSTATE_def,
    armv9_p2Theory.HavePANExt_def, armv9_p2Theory.HaveMTEExt_def,
    armv9_p2Theory.HaveGCS_def, armv9_p2Theory.HaveDITExt_def,
    armv9_p2Theory.HaveUAOExt_def, armv9_p2Theory.HaveFeatNMI_def,
    armv9_p2Theory.HaveSSBSExt_def, armv9_p2Theory.HaveBTIExt_def,
    armv9_p1Theory.IsFeatureImplemented_def, snapshot_select]) >>
  drule snapshot_a64_read >>
  simp[branch_outcomes_def] >> metis_tac[]
QED


val debug_simps =
  [branch_outcomes_bind, branch_outcomes_primitives, branch_outcomes_assert,
   branch_outcomes_if, sail2_concurrency_interfaceTheory.bind_def,
   sail2_monadic_combinatorsTheory.and_boolM_def,
   sail2_monadic_combinatorsTheory.or_boolM_def,
   undefined_overrideTheory.undefined_bitvector0_def, LET_THM,
   pairTheory.UNCURRY, oneTheory.one_case_def]

Triviality debug_pure_strengthen:
  branch_outcomes m a (λv z. z = a) (λe z. F) ⇒
  (∀v. normal v a) ⇒ branch_outcomes m a normal thrown
Proof
  simp[branch_outcomes_def] >> metis_tac[]
QED

Triviality debug_catch_read:
  branch_outcomes m a normal (λe z. F) ⇒
  branch_outcomes (try_catchS m h) a normal (λe z. F)
Proof
  simp[branch_outcomes_def, sail2_state_monadTheory.try_catchS_def,
       pred_setTheory.IN_BIGUNION_IMAGE, pairTheory.EXISTS_PROD] >>
  strip_tac >> conj_tac >> rpt strip_tac >>
  Cases_on `p_1` >> gvs[sail2_state_monadTheory.returnS_def] >>
  rename1 `Ex err` >>
  Cases_on `err` >> gvs[] >> metis_tac[]
QED

Triviality debug_lift_read:
  branch_outcomes m a normal (λe z. F) ⇒
  branch_outcomes (liftRS m) a normal (λe z. F)
Proof
  simp[sail2_state_monadTheory.liftRS_def, debug_catch_read]
QED

Triviality entry_edscr_write_preserves:
  branch_outcomes (EDSCR_write edscr) a
    (λu z. FeatureImpl_ref.read_from z.regstate = FeatureImpl_ref.read_from a.regstate ∧
           PSTATE_ref.read_from z.regstate = PSTATE_ref.read_from a.regstate)
    (λe z. F)
Proof
  simp (debug_simps @ [EDSCR_write_def, armv9_typesTheory.EDSCR_ref_def,
    armv9_typesTheory.MDCCSR_EL0_ref_def, armv9_typesTheory.FeatureImpl_ref_def,
    armv9_typesTheory.PSTATE_ref_def])
QED

Triviality debug_edscr_read:
  branch_outcomes (EDSCR_read ()) a (λv z. z = a) (λe z. F)
Proof
  mp_tac edscr_read_status >> simp[branch_outcomes_def] >> metis_tac[]
QED

Triviality debug_halted_read:
  branch_outcomes (Halted ()) a (λv z. z = a) (λe z. F)
Proof
  simp_tac bool_ss (debug_simps @ [armv9_p1Theory.Halted_def]) >>
  irule debug_pure_strengthen >> simp[debug_edscr_read] >>
  gen_tac >> IF_CASES_TAC >> simp[debug_edscr_read]
QED

Triviality debug_scr_read:
  branch_outcomes (SCR_GEN_read ()) a (λv z. z = a) (λe z. F)
Proof
  simp (debug_simps @ [armv9_p1Theory.SCR_GEN_read_def,
     armv9_p1Theory.HaveEL_def, armv9_p1Theory.HaveAArch64_def,
     armv9_p1Theory.IsFeatureImplemented_def]) >>
  simp debug_simps
QED

Triviality debug_secure_auth_read:
  branch_outcomes (ExternalSecureInvasiveDebugEnabled ()) a (λv z. z = a) (λe z. F)
Proof
  simp (debug_simps @ [armv9_p1Theory.ExternalSecureInvasiveDebugEnabled_def,
    armv9_p1Theory.ExternalInvasiveDebugEnabled_def, armv9_p1Theory.HaveEL_def]) >>
  simp debug_simps
QED

Triviality debug_width_read:
  el ≠ EL0 ⇒ branch_outcomes (ELUsingAArch32 el) a (λv z. z = a) (λe z. F)
Proof
  disch_then (mp_tac o MATCH_MP read_exception_level_width) >>
  simp[branch_outcomes_def] >> metis_tac[]
QED

Triviality debug_nonzero_els:
  EL1 ≠ EL0 ∧ EL2 ≠ EL0 ∧ EL3 ≠ EL0
Proof
  EVAL_TAC >> simp[wordsTheory.dimword_2]
QED

Triviality debug_secure_el2_read:
  branch_outcomes (IsSecureEL2Enabled ()) a (λv z. z = a) (λe z. F)
Proof
  simp (debug_simps @ [armv9_p1Theory.IsSecureEL2Enabled_def,
    armv9_p1Theory.HaveEL_def, armv9_p1Theory.HaveSecureEL2Ext_def,
    armv9_p1Theory.IsFeatureImplemented_def, debug_width_read, debug_nonzero_els])
QED

Triviality debug_el2_read:
  branch_outcomes (EL2Enabled ()) a (λv z. z = a) (λe z. F)
Proof
  simp_tac bool_ss (debug_simps @ [armv9_p1Theory.EL2Enabled_def,
    armv9_p1Theory.HaveEL_def]) >>
  irule debug_pure_strengthen >> simp[debug_scr_read] >>
  simp[debug_secure_el2_read]
QED

Triviality debug_rme_read:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ⇒
  HaveRME () a = {(Value F,a)}
Proof
  simp[armv9_typesTheory.FeatureImpl_ref_def, rme_disabled]
QED

Triviality debug_return_bind:
  bindS (returnS v) k = k v
Proof
  simp[FUN_EQ_THM, sail2_state_monadTheory.bindS_def,
       sail2_state_monadTheory.returnS_def]
QED

Triviality debug_lift_return:
  liftRS (returnS v) = returnS v
Proof
  simp[FUN_EQ_THM, sail2_state_monadTheory.liftRS_def,
       sail2_state_monadTheory.try_catchS_def, sail2_state_monadTheory.returnS_def]
QED

Triviality debug_lift_reg:
  liftRS (read_regS ref) = read_regS ref
Proof
  simp[FUN_EQ_THM, sail2_state_monadTheory.liftRS_def,
       sail2_state_monadTheory.try_catchS_def, sail2_state_monadTheory.read_regS_def,
       sail2_state_monadTheory.readS_def, sail2_state_monadTheory.returnS_def]
QED

Triviality debug_lift_assert:
  branch_outcomes (liftRS (assert_expS guard msg)) a normal (λe z. F) ⇔
  (guard ⇒ normal () a)
Proof
  Cases_on `guard`
  >- simp[sail2_state_monadTheory.assert_expS_def, debug_lift_return,
          branch_outcomes_primitives] >>
  simp[sail2_state_monadTheory.assert_expS_def, branch_outcomes_def,
       sail2_state_monadTheory.failS_def, sail2_state_monadTheory.liftRS_def,
       sail2_state_monadTheory.try_catchS_def]
QED

Triviality debug_lift_rme_read:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ⇒
  liftRS (HaveRME ()) a = {(Value F,a)}
Proof
  simp[sail2_state_monadTheory.liftRS_def, sail2_state_monadTheory.try_catchS_def,
       sail2_state_monadTheory.returnS_def, debug_rme_read]
QED

Triviality debug_lift_width:
  branch_outcomes (liftRS (ELUsingAArch32 EL3)) a (λv z. z = a) (λe z. F)
Proof
  irule debug_lift_read >> simp[debug_width_read, debug_nonzero_els]
QED

Triviality debug_state_at_el_read:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ⇒
  branch_outcomes (SecurityStateAtEL el) a (λv z. z = a) (λe z. F)
Proof
  strip_tac >>
  simp_tac bool_ss [armv9_p1Theory.SecurityStateAtEL_def,
    sail2_concurrency_interfaceTheory.try_catch_def, sail2_concurrency_interfaceTheory.liftR_def,
    sail2_concurrency_interfaceTheory.bind_def, undefined_overrideTheory.undefined_bitvector0_def,
    debug_lift_return, debug_return_bind, LET_THM] >>
  irule debug_catch_read >>
  pure_once_rewrite_tac[branch_outcomes_bind] >>
  pure_once_rewrite_tac[branch_outcomes_def] >>
  simp[debug_lift_rme_read, debug_return_bind] >>
  simp (debug_simps @ [armv9_p1Theory.HaveEL_def, debug_lift_reg,
    debug_lift_assert, debug_lift_width]) >>
  rpt strip_tac >> disj2_tac >> irule debug_pure_strengthen >>
  simp[debug_lift_width] >> irule debug_lift_read >> simp[debug_el2_read]
QED

Triviality debug_current_security_read:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ⇒
  branch_outcomes (CurrentSecurityState ()) a (λv z. z = a) (λe z. F)
Proof
  simp (debug_simps @ [armv9_p1Theory.CurrentSecurityState_def, debug_state_at_el_read])
QED

Triviality debug_rme_outcomes:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ⇒
  (branch_outcomes (HaveRME ()) a normal thrown ⇔ normal F a)
Proof
  simp[branch_outcomes_def, debug_rme_read]
QED

Triviality debug_frame_write:
  (∀z. FeatureImpl_ref.read_from z.regstate = FeatureImpl_ref.read_from a.regstate ∧
       PSTATE_ref.read_from z.regstate = PSTATE_ref.read_from a.regstate ⇒ normal () z) ⇒
  branch_outcomes (EDSCR_write edscr) a normal thrown
Proof
  strip_tac >> mp_tac entry_edscr_write_preserves >>
  simp[branch_outcomes_def] >> metis_tac[]
QED

val debug_controls = [armv9_p1Theory.HaveEL_def, armv9_p1Theory.UNKNOWN_bit_def,
  armv9_p1Theory.UNKNOWN_bits_def, armv9_p1Theory.undefined_SecurityState_def,
  undefined_overrideTheory.internal_pick1_def, debug_rme_outcomes,
  debug_width_read, debug_nonzero_els]

(* Reason about reads by their unchanged state, not by their result bits. *)
val debug_read_tac = (irule debug_pure_strengthen >>
  simp[debug_edscr_read, debug_halted_read, debug_scr_read, debug_secure_el2_read,
       debug_width_read, debug_nonzero_els, debug_secure_auth_read, debug_current_security_read])

Triviality entry_update_edscr_preserves:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ∧
  (PSTATE_ref.read_from a.regstate).ProcState_EL ≠ EL0 ⇒
  branch_outcomes (UpdateEDSCRFields ()) a
    (λu z. PSTATE_ref.read_from z.regstate = PSTATE_ref.read_from a.regstate)
    (λe z. F)
Proof
  strip_tac >>
  simp (debug_simps @ debug_controls @ [UpdateEDSCRFields_def]) >>
  debug_read_tac >> gen_tac >> IF_CASES_TAC >> simp[] >>
  debug_read_tac >> gen_tac >> irule debug_frame_write >>
  rpt strip_tac >> fs[debug_rme_outcomes]
  >- (rpt (FIRST [debug_read_tac >> gen_tac,
                  irule debug_frame_write >> rpt strip_tac >> fs[]])) >>
  debug_read_tac >> gen_tac >> simp[debug_rme_outcomes] >>
  debug_read_tac >> gen_tac >> irule debug_frame_write >> rpt strip_tac >> fs[] >>
  debug_read_tac >> gen_tac >> simp[] >>
  rpt (FIRST [debug_read_tac >> gen_tac,
              irule debug_frame_write >> rpt strip_tac >> fs[],
              goal_term (fn tm => if boolSyntax.is_cond tm then COND_CASES_TAC else NO_TAC)])
QED

Triviality entry_update_edscr_effect:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ∧
  (PSTATE_ref.read_from a.regstate).ProcState_EL ≠ EL0 ⇒
  branch_outcomes (UpdateEDSCRFields ()) a
    (λu z. (PSTATE_ref.read_from z.regstate).ProcState_EL =
           (PSTATE_ref.read_from a.regstate).ProcState_EL)
    (λe z. ¬IsSEE e ∧ ¬IsExceptionTaken e)
Proof
  strip_tac >> drule_all entry_update_edscr_preserves >>
  simp[branch_outcomes_def] >> metis_tac[]
QED


val report_simps =
  [branch_outcomes_bind, branch_outcomes_primitives, branch_outcomes_assert,
   branch_outcomes_if, sail2_concurrency_interfaceTheory.bind_def,
   sail2_monadic_combinatorsTheory.and_boolM_def,
   sail2_monadic_combinatorsTheory.or_boolM_def,
   undefined_overrideTheory.undefined_int0_def,
   undefined_overrideTheory.undefined_bitvector0_def, LET_THM, pairTheory.UNCURRY]

Triviality report_return_bind:
  bindS (returnS v) k = k v
Proof
  simp[FUN_EQ_THM, sail2_state_monadTheory.bindS_def,
       sail2_state_monadTheory.returnS_def]
QED

(* The class and instruction-length calculations do not write registers.
   Assertions and the default Unreachable cannot produce Throw outcomes. *)
Triviality report_class_read:
  branch_outcomes (AArch64_ExceptionClass exclass el) a
    (λv z. z = a) (λe z. F)
Proof
  simp_tac bool_ss [AArch64_ExceptionClass_def, LET_THM,
                    sail2_concurrency_interfaceTheory.bind_def] >>
  irule branch_read_cont >> reverse conj_tac
  >- (simp (report_simps @
        [armv9_p1Theory.UsingAArch32_def, armv9_p1Theory.HaveAArch32_def,
         armv9_p1Theory.HaveAArch64_def, armv9_p1Theory.IsFeatureImplemented_def]) >>
      simp report_simps) >>
  gen_tac >>
  simp_tac bool_ss [undefined_overrideTheory.undefined_int0_def,
                    report_return_bind] >>
  irule branch_read_cont >> reverse conj_tac
  >- (Cases_on `exclass` >>
      simp_tac bool_ss (armv9_typesTheory.Exception_case_def ::
        armv9_p1Theory.Unreachable_def :: report_simps)) >>
  qx_gen_tac `class_data` >> PairCases_on `class_data` >>
  simp (ThisInstrLength_def :: report_simps) >> simp report_simps
QED

val report_eval_simps =
  [sail2_concurrency_interfaceTheory.bind_def,
   sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def,
   sail2_state_monadTheory.read_regS_def, sail2_state_monadTheory.readS_def,
   sail2_state_monadTheory.assert_expS_def,
   pred_setTheory.BIGUNION_INSERT, pred_setTheory.IMAGE_INSERT,
   sail2_monadic_combinatorsTheory.and_boolM_def,
   sail2_monadic_combinatorsTheory.or_boolM_def,
   undefined_overrideTheory.undefined_bitvector0_def,
   undefined_overrideTheory.undefined_bool0_def, LET_THM]

Triviality report_el3_width:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ⇒
  ELUsingAArch32 EL3 a = {(Value F, a)}
Proof
  strip_tac >>
  `¬HaveAArch32EL EL3` by (EVAL_TAC >> simp[wordsTheory.dimword_2]) >>
  `HaveAArch64 () a = {(Value T,a)}` by
    (simp (report_eval_simps @ [armv9_p1Theory.HaveAArch64_def,
       armv9_p1Theory.IsFeatureImplemented_def]) >>
     simp[aslLemmasTheory.asl_features_v94_eq] >> EVAL_TAC) >>
  simp (report_eval_simps @
    [armv9_p1Theory.ELUsingAArch32_def, armv9_p1Theory.IsSecureBelowEL3_def,
     armv9_p1Theory.HaveEL_def, armv9_p1Theory.SCR_GEN_read_def,
     armv9_p1Theory.ELStateUsingAArch32_def, armv9_p1Theory.ELStateUsingAArch32K_def]) >>
  simp (pairTheory.UNCURRY :: report_eval_simps)
QED

Triviality report_security_read:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ∧
  (PSTATE_ref.read_from a.regstate).ProcState_EL = EL0 ⇒
  CurrentSecurityState () a =
    {(Value (if get_SCR_EL3_Type_NS (SCR_EL3_ref.read_from a.regstate) = 1w
             then SS_NonSecure else SS_Secure), a)}
Proof
  strip_tac >>
  `HaveRME () a = {(Value F,a)}` by
    (irule rme_disabled >> fs[armv9_typesTheory.FeatureImpl_ref_def]) >>
  `EL0 ≠ EL2 ∧ EL0 ≠ EL3` by (EVAL_TAC >> simp[wordsTheory.dimword_2]) >>
  simp (report_eval_simps @ [armv9_p1Theory.CurrentSecurityState_def,
    armv9_p1Theory.SecurityStateAtEL_def, armv9_p1Theory.HaveEL_def,
    sail2_concurrency_interfaceTheory.try_catch_def,
    sail2_concurrency_interfaceTheory.liftR_def,
    sail2_state_monadTheory.try_catchS_def, sail2_state_monadTheory.liftRS_def,
    report_el3_width])
QED

val report_register_simps =
  [armv9_typesTheory.FeatureImpl_ref_def, armv9_typesTheory.PSTATE_ref_def,
   armv9_typesTheory.ESR_EL1_ref_def, armv9_typesTheory.ESR_EL2_ref_def,
   armv9_typesTheory.ESR_EL3_ref_def, armv9_typesTheory.FAR_EL1_ref_def,
   armv9_typesTheory.FAR_EL2_ref_def, armv9_typesTheory.FAR_EL3_ref_def,
   armv9_typesTheory.PFAR_EL1_ref_def, armv9_typesTheory.PFAR_EL2_ref_def,
   armv9_typesTheory.MFAR_EL3_ref_def, armv9_typesTheory.HPFAR_EL2_ref_def]

Triviality report_setters:
  (FeatureImpl_ref.read_from a.regstate = features ∧ PSTATE_ref.read_from a.regstate = ps ⇒
   branch_outcomes (ESR_set el syndrome) a
    (λu z. FeatureImpl_ref.read_from z.regstate = features ∧
           PSTATE_ref.read_from z.regstate = ps) (λe z. F)) ∧
  (FeatureImpl_ref.read_from a.regstate = features ∧ PSTATE_ref.read_from a.regstate = ps ⇒
   branch_outcomes (FAR_set el va) a
    (λu z. FeatureImpl_ref.read_from z.regstate = features ∧
           PSTATE_ref.read_from z.regstate = ps) (λe z. F)) ∧
  (FeatureImpl_ref.read_from a.regstate = features ∧ PSTATE_ref.read_from a.regstate = ps ⇒
   branch_outcomes (PFAR_set el pa) a
    (λu z. FeatureImpl_ref.read_from z.regstate = features ∧
           PSTATE_ref.read_from z.regstate = ps) (λe z. F))
Proof
  simp (report_simps @ report_register_simps @
    [ESR_set_def, FAR_set_def, PFAR_set_def, HavePFAR_def, armv9_p1Theory.HaveRME_def,
     armv9_p1Theory.IsFeatureImplemented_def, armv9_p1Theory.Unreachable_def]) >>
  simp (report_simps @ report_register_simps)
QED

Triviality report_sequence:
  branch_outcomes m a (λ(u:unit) z. P z) thrown ∧
  (∀z. P z ⇒ branch_outcomes (k ()) z (λ(u:unit) z. P z) thrown) ⇒
  branch_outcomes (bindS m k) a (λ(u:unit) z. P z) thrown
Proof
  simp[branch_outcomes_bind, branch_outcomes_def] >> metis_tac[]
QED

Triviality report_secure_el2:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ⇒
  IsSecureEL2Enabled () a =
    {(Value (get_SCR_EL3_Type_EEL2 (SCR_EL3_ref.read_from a.regstate) = 1w),a)}
Proof
  strip_tac >>
  `HaveSecureEL2Ext () a = {(Value T,a)}` by
    (simp (report_eval_simps @ [armv9_p1Theory.HaveSecureEL2Ext_def,
       armv9_p1Theory.IsFeatureImplemented_def]) >>
     simp[aslLemmasTheory.asl_features_v94_eq] >> EVAL_TAC) >>
  simp (report_eval_simps @ [armv9_p1Theory.IsSecureEL2Enabled_def,
     armv9_p1Theory.HaveEL_def, report_el3_width])
QED

Triviality report_current_secure:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ∧
  (PSTATE_ref.read_from a.regstate).ProcState_EL = EL0 ⇒
  branch_outcomes
    (and_boolM (IsSecureEL2Enabled ())
      (bindS (CurrentSecurityState ()) (λss. returnS (ss = SS_Secure)))) a
    (λv z. z = a) (λe z. F)
Proof
  strip_tac >>
  drule report_secure_el2 >> strip_tac >>
  drule_all report_security_read >> strip_tac >>
  simp (report_eval_simps @ [branch_outcomes_def]) >>
  IF_CASES_TAC >> simp (report_eval_simps @ [branch_outcomes_def])
QED

Triviality report_hpfar_write:
  FeatureImpl_ref.read_from (HPFAR_EL2_ref.write_to v r) = FeatureImpl_ref.read_from r ∧
  PSTATE_ref.read_from (HPFAR_EL2_ref.write_to v r) = PSTATE_ref.read_from r
Proof
  simp report_register_simps
QED

Triviality report_current_secure_preserves:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ∧
  PSTATE_ref.read_from a.regstate = ps ∧ ps.ProcState_EL = EL0 ⇒
  branch_outcomes
    (and_boolM (IsSecureEL2Enabled ())
      (bindS (CurrentSecurityState ()) (λss. returnS (ss = SS_Secure)))) a
    (λv z. FeatureImpl_ref.read_from z.regstate = features_of asl_profile_v94 ∧
           PSTATE_ref.read_from z.regstate = ps) (λe z. F)
Proof
  strip_tac >>
  `branch_outcomes
     (and_boolM (IsSecureEL2Enabled ())
      (bindS (CurrentSecurityState ()) (λss. returnS (ss = SS_Secure)))) a
     (λv z. z = a) (λe z. F)` by (irule report_current_secure >> simp[]) >>
  fs[branch_outcomes_def] >> metis_tac[]
QED

(* Retain PSTATE as well as FeatureImpl across the reporting stages. *)
Triviality entry_report_preserves:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ∧
  (PSTATE_ref.read_from a.regstate).ProcState_EL = EL0 ⇒
  branch_outcomes (AArch64_ReportException exinfo target) a
    (λu z. FeatureImpl_ref.read_from z.regstate = features_of asl_profile_v94 ∧
           PSTATE_ref.read_from z.regstate = PSTATE_ref.read_from a.regstate)
    (λe z. F)
Proof
  strip_tac >>
  simp_tac bool_ss [AArch64_ReportException_def, LET_THM,
                    sail2_concurrency_interfaceTheory.bind_def,
                    undefined_overrideTheory.undefined_int0_def,
                    undefined_overrideTheory.undefined_bitvector0_def, report_return_bind] >>
  irule branch_read_cont >> reverse conj_tac >- simp[report_class_read] >>
  qx_gen_tac `class_il` >> PairCases_on `class_il` >>
  simp_tac bool_ss [pairTheory.UNCURRY, LET_THM, oneTheory.one_case_def] >>
  ho_match_mp_tac report_sequence >> reverse conj_tac
  >- (rpt strip_tac >>
      simp (report_simps @ [report_setters, armv9_p1Theory.HaveRME_def,
        HavePFAR_def, armv9_p1Theory.IsFeatureImplemented_def, armv9_p1Theory.UNKNOWN_bits_def]) >>
      simp (report_setters :: report_simps)) >>
  ho_match_mp_tac report_sequence >> conj_tac
  >- (ho_match_mp_tac report_sequence >> conj_tac
      >- simp[report_setters] >>
      rpt strip_tac >>
      simp (report_simps @ [report_setters, armv9_p1Theory.UNKNOWN_bits_def])) >>
  rpt strip_tac >>
  simp[branch_outcomes_bind, branch_outcomes_primitives, branch_outcomes_if,
       report_hpfar_write, report_current_secure_preserves, armv9_p1Theory.UNKNOWN_bits_def,
       undefined_overrideTheory.undefined_bitvector0_def]
QED

val vector_base = [sail2_concurrency_interfaceTheory.bind_def,
  LET_THM, oneTheory.one_case_def, pairTheory.UNCURRY]
val vector_outcomes = vector_base @ [branch_outcomes_bind,
  branch_outcomes_primitives, branch_outcomes_assert, branch_outcomes_if]
val vector_bool = [sail2_monadic_combinatorsTheory.and_boolM_def,
  sail2_monadic_combinatorsTheory.or_boolM_def]

(* Weaken a read-only effect without computing the returned value. *)
Triviality vector_observe_read:
  branch_outcomes m a (λv z. z = a) (λe z. F) ∧ (∀v. normal v a) ⇒
  branch_outcomes m a normal thrown
Proof
  simp[branch_outcomes_def] >> metis_tac[]
QED

Triviality vector_level_constants:
  EL2 ≠ EL0 ∧ EL3 ≠ EL0
Proof
  simp[EL2_def, EL3_def, EL0_def, wordsTheory.dimword_2]
QED

Triviality vector_read_el_width:
  el ≠ EL0 ⇒ branch_outcomes (ELUsingAArch32 el) a (λv z. z = a) (λe z. F)
Proof
  strip_tac >> drule read_exception_level_width >>
  simp[branch_outcomes_def] >> metis_tac[]
QED

Triviality vector_read_scr:
  branch_outcomes (SCR_GEN_read ()) a (λv z. z = a) (λe z. F)
Proof
  simp (vector_outcomes @ vector_bool @ [SCR_GEN_read_def, HaveEL_def, HaveAArch64_def,
    IsFeatureImplemented_def, undefined_overrideTheory.undefined_bitvector0_def]) >>
  simp vector_outcomes
QED

Triviality vector_read_secure_el2:
  branch_outcomes (IsSecureEL2Enabled ()) a (λv z. z = a) (λe z. F)
Proof
  simp (vector_outcomes @ vector_bool @
    [IsSecureEL2Enabled_def, HaveEL_def, HaveSecureEL2Ext_def,
     IsFeatureImplemented_def, vector_read_el_width, vector_level_constants])
QED

Triviality vector_read_el2_enabled:
  branch_outcomes (EL2Enabled ()) a (λv z. z = a) (λe z. F)
Proof
  simp_tac bool_ss (vector_outcomes @ vector_bool @ [EL2Enabled_def, HaveEL_def]) >>
  irule vector_observe_read >> simp[vector_read_scr, vector_read_secure_el2]
QED

Triviality vector_read_host_at_el:
  branch_outcomes (ELIsInHost el) a (λv z. z = a) (λe z. F)
Proof
  simp_tac bool_ss (vector_outcomes @ vector_bool @
    [ELIsInHost_def, HaveVirtHostExt_def, IsFeatureImplemented_def]) >>
  simp (vector_read_el2_enabled :: Unreachable_def :: vector_outcomes) >>
  disj2_tac >> irule vector_observe_read >>
  simp[vector_read_el_width, vector_level_constants, vector_read_el2_enabled]
QED

Triviality vector_read_effective_tbi:
  el ≠ EL0 ⇒ branch_outcomes (EffectiveTBI addr instr el) a (λv z. z = a) (λe z. F)
Proof
  strip_tac >>
  simp (vector_outcomes @ vector_bool @
    [EffectiveTBI_def, undefined_overrideTheory.undefined_bitvector0_def, HaveEL_def,
     S1TranslationRegime_def, HavePACExt_def, HaveVirtHostExt_def, IsFeatureImplemented_def]) >>
  irule vector_observe_read >> simp[vector_read_el_width, vector_read_host_at_el]
QED

Triviality vector_read_top:
  el ≠ EL0 ⇒ branch_outcomes (AddrTop addr instr el) a (λv z. z = a) (λe z. F)
Proof
  strip_tac >>
  simp (vector_outcomes @ [AddrTop_def, HaveEL_def, S1TranslationRegime_def]) >>
  irule vector_observe_read >> simp[vector_read_el_width, vector_read_effective_tbi]
QED

Triviality vector_read_using_aarch32:
  branch_outcomes (UsingAArch32 ()) a (λv z. z = a) (λe z. F)
Proof
  simp (vector_outcomes @ vector_bool @
    [UsingAArch32_def, HaveAArch32_def, HaveAArch64_def, IsFeatureImplemented_def])
QED

Triviality vector_read_addr:
  el ≠ EL0 ⇒ branch_outcomes (AArch64_BranchAddr addr el) a (λv z. z = a) (λe z. F)
Proof
  strip_tac >>
  simp_tac bool_ss (AArch64_BranchAddr_def :: vector_base) >>
  irule branch_read_cont >> simp[vector_read_using_aarch32] >>
  simp (IsInHost_def :: vector_outcomes @ vector_bool) >> rpt strip_tac >>
  irule vector_observe_read >> simp[vector_read_top, vector_read_host_at_el]
QED

Triviality vector_spe_disabled:
  ¬access_list_dec (features_of asl_profile_v94) (num_of_Feature FEAT_SPE)
Proof
  simp[aslLemmasTheory.asl_features_v94_eq] >> EVAL_TAC
QED

val vector_registers = [armv9_typesTheory.PSTATE_ref_def,
  armv9_typesTheory.FeatureImpl_ref_def, armv9_typesTheory.PC_ref_def,
  armv9_typesTheory.BranchTaken_ref_def]

(* The address is arbitrary here. Only the PC and the branch flag are written. *)
Triviality exception_branch_effect:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ∧
  (PSTATE_ref.read_from a.regstate).ProcState_EL ≠ EL0 ⇒
  branch_outcomes (BranchTo (addr:word64) BranchType_EXCEPTION F) a
    (λu z. (PSTATE_ref.read_from z.regstate).ProcState_EL =
             (PSTATE_ref.read_from a.regstate).ProcState_EL ∧
           (PSTATE_ref.read_from z.regstate).ProcState_nRW = 0w ∧
           FeatureImpl_ref.read_from z.regstate = features_of asl_profile_v94)
    (λe z. ¬IsSEE e ∧ ¬IsExceptionTaken e)
Proof
  strip_tac >>
  simp (vector_outcomes @ vector_bool @
    [BranchTo_def, Hint_Branch_def, wordsTheory.word_len_def, wordsTheory.dimindex_64]) >>
  irule vector_observe_read >> simp[vector_read_using_aarch32] >>
  rpt strip_tac >> irule vector_observe_read >> simp[vector_read_addr] >>
  simp (vector_outcomes @ [HaveBRBExt_def, HaveStatisticalProfiling_def,
    IsFeatureImplemented_def, vector_spe_disabled]) >>
  fs vector_registers
QED


val halt_simps = [branch_outcomes_bind, branch_outcomes_primitives,
  branch_outcomes_if, branch_outcomes_assert,
  sail2_concurrency_interfaceTheory.bind_def,
  sail2_monadic_combinatorsTheory.and_boolM_def,
  sail2_monadic_combinatorsTheory.or_boolM_def, LET_THM, oneTheory.one_case_def]

val halt_eval_simps = [sail2_concurrency_interfaceTheory.bind_def,
  sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.read_regS_def,
  sail2_state_monadTheory.readS_def, sail2_state_monadTheory.returnS_def,
  sail2_state_monadTheory.assert_expS_def,
  sail2_state_monadTheory.try_catchS_def, sail2_state_monadTheory.liftRS_def,
  sail2_concurrency_interfaceTheory.try_catch_def, sail2_concurrency_interfaceTheory.liftR_def,
  sail2_monadic_combinatorsTheory.and_boolM_def,
  sail2_monadic_combinatorsTheory.or_boolM_def, LET_THM, oneTheory.one_case_def,
  undefined_overrideTheory.undefined_bitvector0_def, undefined_overrideTheory.undefined_bool0_def,
  pred_setTheory.BIGUNION_INSERT, pred_setTheory.IMAGE_INSERT]

Triviality halt_width_el3:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ⇒
  ELUsingAArch32 EL3 a = {(Value F,a)}
Proof
  strip_tac >>
  `¬HaveAArch32EL EL3` by (EVAL_TAC >> simp[wordsTheory.dimword_2]) >>
  `HaveAArch64 () a = {(Value T,a)}` by
    (simp (halt_eval_simps @ [HaveAArch64_def, IsFeatureImplemented_def]) >>
     simp[aslLemmasTheory.asl_features_v94_eq] >> EVAL_TAC) >>
  simp (halt_eval_simps @
    [ELUsingAArch32_def, IsSecureBelowEL3_def, HaveEL_def, SCR_GEN_read_def,
     ELStateUsingAArch32_def, ELStateUsingAArch32K_def]) >>
  simp (pairTheory.UNCURRY :: halt_eval_simps)
QED

Triviality halt_el2_enabled:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ⇒
  ∃b. EL2Enabled () a = {(Value b,a)}
Proof
  strip_tac >>
  `HaveAArch64 () a = {(Value T,a)} ∧ HaveSecureEL2Ext () a = {(Value T,a)}` by
    (simp (halt_eval_simps @ [HaveAArch64_def, HaveSecureEL2Ext_def, IsFeatureImplemented_def]) >>
     simp[aslLemmasTheory.asl_features_v94_eq] >> EVAL_TAC) >>
  simp (halt_eval_simps @ [EL2Enabled_def, IsSecureEL2Enabled_def, SCR_GEN_read_def,
                          HaveEL_def, halt_width_el3]) >>
  IF_CASES_TAC >> simp (halt_eval_simps @ [HaveEL_def, halt_width_el3])
QED

Triviality halt_rme:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ⇒
  HaveRME () a = {(Value F,a)}
Proof
  simp[armv9_typesTheory.FeatureImpl_ref_def, rme_disabled]
QED

Triviality halt_security_read:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ⇒
  branch_outcomes (CurrentSecurityState ()) a (λv z. z = a) (λe z. F)
Proof
  strip_tac >> drule halt_el2_enabled >> strip_tac >>
  `EL2 ≠ EL3` by (EVAL_TAC >> simp[wordsTheory.dimword_2]) >>
  drule halt_width_el3 >> strip_tac >>
  Cases_on `(PSTATE_ref.read_from a.regstate).ProcState_EL = EL3`
  >- simp (halt_eval_simps @ [branch_outcomes_def, CurrentSecurityState_def,
       SecurityStateAtEL_def, halt_rme, HaveEL_def]) >>
  Cases_on `(PSTATE_ref.read_from a.regstate).ProcState_EL = EL2` >>
  Cases_on `b` >>
  simp (halt_eval_simps @ [branch_outcomes_def, CurrentSecurityState_def,
    SecurityStateAtEL_def, halt_rme, HaveEL_def, sail2_state_monadTheory.failS_def])
QED

Triviality halt_tme_cont:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ∧
  branch_outcomes (k F) a normal thrown ⇒
  branch_outcomes (bindS (and_boolM (HaveTME ()) m) k) a normal thrown
Proof
  simp halt_simps >> strip_tac >>
  simp[armv9_typesTheory.FeatureImpl_ref_def, branch_outcomes_def, tme_disabled,
       sail2_state_monadTheory.returnS_def] >>
  fs[armv9_typesTheory.FeatureImpl_ref_def, branch_outcomes_def, tme_disabled,
     sail2_state_monadTheory.returnS_def]
QED

Triviality halt_rme_outcomes:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ⇒
  (branch_outcomes (HaveRME ()) a normal thrown ⇔ normal F a)
Proof
  simp[branch_outcomes_def, halt_rme]
QED

Triviality halt_a64_outcomes:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ⇒
  (branch_outcomes (UsingAArch32 ()) a normal thrown ⇔ normal F a)
Proof
  strip_tac >>
  simp (halt_simps @ [UsingAArch32_def, HaveAArch32_def,
    HaveAArch64_def, IsFeatureImplemented_def]) >>
  simp[aslLemmasTheory.asl_features_v94_eq] >> EVAL_TAC
QED

Triviality halt_this_addr:
  branch_outcomes (ThisInstrAddr 64 : word64 M) a (λv z. z = a) (λe z. F)
Proof
  simp (ThisInstrAddr_def :: halt_simps)
QED

Triviality halt_weaken_read:
  branch_outcomes m a (λv z. z = a) (λe z. F) ⇒
  (∀v. normal v a) ⇒ branch_outcomes m a normal thrown
Proof
  simp[branch_outcomes_def] >> metis_tac[]
QED

Triviality halt_snapshot_cont:
  branch_outcomes (GetPSRFromPSTATE DebugState 64) a (λ(v:word64) z. z = a)
    (λe z. ¬IsSEE e ∧ ¬IsExceptionTaken e) ∧
  (∀v:word64. normal v a) ⇒
  branch_outcomes (GetPSRFromPSTATE DebugState 64) a normal
    (λe z. ¬IsSEE e ∧ (IsExceptionTaken e ⇒
       (PSTATE_ref.read_from z.regstate).ProcState_EL = q))
Proof
  simp[branch_outcomes_def] >> metis_tac[]
QED

Triviality halt_bti_read:
  branch_outcomes
    (and_boolM (and_boolM (and_boolM (HaveBTIExt ()) (returnS T)) (returnS b))
      (ConstrainUnpredictableBool Unpredictable_ZEROBTYPE)) a
    (λv z. z = a) (λe z. F)
Proof
  simp (halt_simps @ [HaveBTIExt_def, IsFeatureImplemented_def,
    ConstrainUnpredictableBool_def, UNKNOWN_boolean_def,
    undefined_overrideTheory.undefined_bool0_def]) >>
  simp (halt_simps @ [ConstrainUnpredictableBool_def, UNKNOWN_boolean_def,
    undefined_overrideTheory.undefined_bool0_def])
QED

Triviality halt_return_bind:
  bindS (returnS v) k = k v
Proof
  simp[FUN_EQ_THM, sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def]
QED

Triviality halt_bind_assoc:
  branch_outcomes (bindS (bindS m f) k) a normal thrown ⇔
  branch_outcomes (bindS m (λv. bindS (f v) k)) a normal thrown
Proof
  simp[branch_outcomes_bind, branch_outcomes_def] >> metis_tac[]
QED

Triviality halt_frame_cont:
  branch_outcomes m a
    (λ(u:unit) z. FeatureImpl_ref.read_from z.regstate = features_of asl_profile_v94 ∧
          (PSTATE_ref.read_from z.regstate).ProcState_nRW = 0w ∧
          (PSTATE_ref.read_from z.regstate).ProcState_EL = q) (λe z. F) ∧
  (∀z. FeatureImpl_ref.read_from z.regstate = features_of asl_profile_v94 ∧
       (PSTATE_ref.read_from z.regstate).ProcState_nRW = 0w ∧
       (PSTATE_ref.read_from z.regstate).ProcState_EL = q ⇒
       branch_outcomes (k ()) z normal (λe z. ¬IsSEE e ∧ (IsExceptionTaken e ⇒
                    (PSTATE_ref.read_from z.regstate).ProcState_EL = q))) ⇒
  branch_outcomes (bindS m k) a normal (λe z. ¬IsSEE e ∧ (IsExceptionTaken e ⇒
                    (PSTATE_ref.read_from z.regstate).ProcState_EL = q))
Proof
  simp[branch_outcomes_bind, branch_outcomes_def] >> metis_tac[]
QED

val halt_regs = [armv9_typesTheory.FeatureImpl_ref_def, armv9_typesTheory.PSTATE_ref_def,
  armv9_typesTheory.DLR_EL0_ref_def, armv9_typesTheory.DSPSR_EL0_ref_def,
  armv9_typesTheory.EDSCR_ref_def, armv9_typesTheory.MDCCSR_EL0_ref_def]

Triviality halt_edscr_read:
  branch_outcomes (EDSCR_read ()) a (λv z. z = a) (λe z. F)
Proof
  simp (EDSCR_read_def :: halt_simps)
QED

Triviality halt_secure_auth_read:
  branch_outcomes (ExternalSecureInvasiveDebugEnabled ()) a (λv z. z = a) (λe z. F)
Proof
  simp (halt_simps @ [ExternalSecureInvasiveDebugEnabled_def,
    ExternalInvasiveDebugEnabled_def, HaveEL_def]) >> simp halt_simps
QED

val halt_read_tac =
  pure_once_rewrite_tac[branch_outcomes_bind] >> irule halt_weaken_read >>
  (reverse conj_tac >- simp_tac bool_ss [halt_edscr_read, halt_secure_auth_read, halt_this_addr,
    halt_bti_read]) >> gen_tac >> BETA_TAC

fun halt_frame_tac effect_tac =
  irule halt_frame_cont >> (reverse conj_tac >- effect_tac) >> rpt strip_tac >> BETA_TAC

val halt_write_tac = halt_frame_tac
  (simp (EDSCR_write_def :: halt_simps @ halt_regs) >> fs halt_regs)

(* Read back PSTATE in a fresh state after each field update. This avoids
   building a nesting of eight concrete register-file updates. *)
Triviality halt_pstate_stage:
  branch_outcomes (write_regS PSTATE_ref ps) a
    (λu z. FeatureImpl_ref.read_from z.regstate = features_of asl_profile_v94 ∧
          (PSTATE_ref.read_from z.regstate).ProcState_nRW = 0w ∧
          (PSTATE_ref.read_from z.regstate).ProcState_EL = q) (λe z. F) ∧
  (∀z. FeatureImpl_ref.read_from z.regstate = features_of asl_profile_v94 ∧
       (PSTATE_ref.read_from z.regstate).ProcState_nRW = 0w ∧
       (PSTATE_ref.read_from z.regstate).ProcState_EL = q ⇒
       branch_outcomes (k (PSTATE_ref.read_from z.regstate)) z
         (λ(u:unit) z. FeatureImpl_ref.read_from z.regstate = features_of asl_profile_v94 ∧
               (PSTATE_ref.read_from z.regstate).ProcState_nRW = 0w ∧
               (PSTATE_ref.read_from z.regstate).ProcState_EL = q) (λe z. F)) ⇒
  branch_outcomes (bindS (bindS (write_regS PSTATE_ref ps) (λu. read_regS PSTATE_ref)) k) a
    (λ(u:unit) z. FeatureImpl_ref.read_from z.regstate = features_of asl_profile_v94 ∧
          (PSTATE_ref.read_from z.regstate).ProcState_nRW = 0w ∧
          (PSTATE_ref.read_from z.regstate).ProcState_EL = q) (λe z. F)
Proof
  simp[branch_outcomes_bind, branch_outcomes_primitives] >> strip_tac >>
  first_x_assum irule >> simp[]
QED

val halt_pstate_write = simp (branch_outcomes_primitives :: halt_regs) >> fs halt_regs

val halt_pstate_stage_tac = irule halt_pstate_stage >>
  (reverse conj_tac >- halt_pstate_write) >> rpt strip_tac >> BETA_TAC

val halt_pstate_tac =
  pure_once_rewrite_tac[branch_outcomes_bind] >>
  simp_tac bool_ss [branch_outcomes_primitives, UNKNOWN_bits_def,
    undefined_overrideTheory.undefined_bitvector0_def, undefined_overrideTheory.internal_pick1_def] >>
  pure_once_rewrite_tac[branch_outcomes_bind] >> simp_tac bool_ss [branch_outcomes_primitives] >>
  ntac 7 halt_pstate_stage_tac >> halt_pstate_write

Triviality halt_end_outcomes:
  branch_outcomes (EndOfInstruction ()) a (λu z. F)
    (λe z. ¬IsSEE e ∧ (IsExceptionTaken e ⇒
           (PSTATE_ref.read_from z.regstate).ProcState_EL = q)) ⇔
  (PSTATE_ref.read_from a.regstate).ProcState_EL = q
Proof
  simp[EndOfInstruction_def, branch_outcomes_primitives, IsSEE_def, IsExceptionTaken_def]
QED

Triviality halt_update_end:
  branch_outcomes (UpdateEDSCRFields ()) a
    (λu z. (PSTATE_ref.read_from z.regstate).ProcState_EL = q)
    (λe z. ¬IsSEE e ∧ ¬IsExceptionTaken e) ⇒
  branch_outcomes (bindS (UpdateEDSCRFields ()) (λu. EndOfInstruction ())) a (λu z. F)
    (λe z. ¬IsSEE e ∧ (IsExceptionTaken e ⇒
           (PSTATE_ref.read_from z.regstate).ProcState_EL = q))
Proof
  simp[branch_outcomes_bind, halt_end_outcomes] >>
  simp[branch_outcomes_def] >> metis_tac[]
QED

Triviality exception_catch_halt_effect:
  (∀s. FeatureImpl_ref.read_from s.regstate = features_of asl_profile_v94 ∧
       (PSTATE_ref.read_from s.regstate).ProcState_nRW = 0w ⇒
       branch_outcomes (GetPSRFromPSTATE DebugState 64) s (λ(v:word64) z. z = s)
         (λe z. ¬IsSEE e ∧ ¬IsExceptionTaken e)) ∧
  (∀s. FeatureImpl_ref.read_from s.regstate = features_of asl_profile_v94 ∧
       (PSTATE_ref.read_from s.regstate).ProcState_nRW = 0w ∧
       (PSTATE_ref.read_from s.regstate).ProcState_EL ≠ EL0 ⇒
       branch_outcomes (UpdateEDSCRFields ()) s
         (λu z. (PSTATE_ref.read_from z.regstate).ProcState_EL =
                (PSTATE_ref.read_from s.regstate).ProcState_EL)
         (λe z. ¬IsSEE e ∧ ¬IsExceptionTaken e)) ∧
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ∧
  (PSTATE_ref.read_from a.regstate).ProcState_EL ≠ EL0 ⇒
  branch_outcomes (Halt DebugHalt_ExceptionCatch) a (λu z. F)
    (λe z. ¬IsSEE e ∧ (IsExceptionTaken e ⇒
           (PSTATE_ref.read_from z.regstate).ProcState_EL =
           (PSTATE_ref.read_from a.regstate).ProcState_EL))
Proof
  rpt strip_tac >>
  simp_tac bool_ss [Halt_def, Halt__1_def, LET_THM, oneTheory.one_case_def,
                    sail2_concurrency_interfaceTheory.bind_def] >>
  irule halt_tme_cont >>
  asm_simp_tac bool_ss [halt_return_bind] >>
  halt_read_tac >> pure_once_rewrite_tac[branch_outcomes_bind] >>
  irule halt_snapshot_cont >> reverse conj_tac
  >- (first_x_assum irule >> simp[]) >>
  gen_tac >> BETA_TAC >> halt_read_tac >>
  (* Save the restart address and debug PSR in the AArch64 registers. *)
  pure_once_rewrite_tac[branch_outcomes_bind] >>
  asm_simp_tac bool_ss [halt_a64_outcomes] >>
  pure_once_rewrite_tac[halt_bind_assoc] >> BETA_TAC >>
  halt_write_tac >> halt_read_tac >>
  pure_once_rewrite_tac[halt_bind_assoc] >> BETA_TAC >>
  halt_write_tac >> halt_read_tac >>
  pure_once_rewrite_tac[halt_bind_assoc] >> BETA_TAC >>
  halt_write_tac >>
  pure_once_rewrite_tac[branch_outcomes_bind] >>
  asm_simp_tac bool_ss [halt_rme_outcomes] >>
  pure_once_rewrite_tac[halt_bind_assoc] >> BETA_TAC >>
  halt_frame_tac
    (pure_once_rewrite_tac[branch_outcomes_bind] >> irule halt_weaken_read >>
     (reverse conj_tac >- asm_simp_tac bool_ss [halt_security_read]) >>
     gen_tac >> BETA_TAC >> simp_tac bool_ss [HaveEL_def] >> IF_CASES_TAC >>
     halt_read_tac
     >- (simp (EDSCR_write_def :: halt_simps @ halt_regs) >> fs halt_regs) >>
     halt_read_tac >> simp (EDSCR_write_def :: halt_simps @ halt_regs) >> fs halt_regs) >>
  halt_read_tac >>
  pure_once_rewrite_tac[halt_bind_assoc] >> BETA_TAC >> halt_write_tac >>
  pure_once_rewrite_tac[branch_outcomes_bind] >>
  asm_simp_tac bool_ss [halt_a64_outcomes] >>
  pure_once_rewrite_tac[halt_bind_assoc] >> BETA_TAC >>
  halt_frame_tac halt_pstate_tac >>
  pure_once_rewrite_tac[branch_outcomes_bind] >> simp_tac bool_ss [branch_outcomes_primitives] >>
  halt_write_tac >> halt_read_tac >>
  pure_once_rewrite_tac[halt_bind_assoc] >> BETA_TAC >> halt_write_tac >>
  irule halt_update_end >>
  first_x_assum (drule_then mp_tac) >> simp[]
QED


val catch_simps = [branch_outcomes_bind, branch_outcomes_primitives,
  branch_outcomes_if, branch_outcomes_assert,
  sail2_concurrency_interfaceTheory.bind_def,
  sail2_monadic_combinatorsTheory.and_boolM_def,
  sail2_monadic_combinatorsTheory.or_boolM_def,
  undefined_overrideTheory.undefined_int0_def,
  undefined_overrideTheory.undefined_bool0_def,
  undefined_overrideTheory.undefined_bitvector0_def, LET_THM,
  pairTheory.UNCURRY, oneTheory.one_case_def]

val catch_eval_simps = [sail2_concurrency_interfaceTheory.bind_def,
  sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.read_regS_def,
  sail2_state_monadTheory.readS_def, sail2_state_monadTheory.returnS_def,
  sail2_state_monadTheory.assert_expS_def,
  sail2_state_monadTheory.try_catchS_def, sail2_state_monadTheory.liftRS_def,
  sail2_concurrency_interfaceTheory.try_catch_def, sail2_concurrency_interfaceTheory.liftR_def,
  sail2_monadic_combinatorsTheory.and_boolM_def,
  sail2_monadic_combinatorsTheory.or_boolM_def, LET_THM, oneTheory.one_case_def,
  undefined_overrideTheory.undefined_bitvector0_def, undefined_overrideTheory.undefined_bool0_def,
  pred_setTheory.BIGUNION_INSERT, pred_setTheory.IMAGE_INSERT]

Triviality catch_read_cont:
  branch_outcomes m a (λv z. z = a) (λe z. F) ∧
  (∀v. branch_outcomes (k v) a normal thrown) ⇒
  branch_outcomes (bindS m k) a normal thrown
Proof
  simp[branch_outcomes_bind, branch_outcomes_def] >> metis_tac[]
QED

Triviality catch_read_as:
  branch_outcomes m a (λv z. z = a) (λe z. F) ⇒
  (∀v. normal v a) ⇒ branch_outcomes m a normal thrown
Proof
  simp[branch_outcomes_def] >> metis_tac[]
QED

Triviality catch_width_el3:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ⇒
  ELUsingAArch32 EL3 a = {(Value F,a)}
Proof
  strip_tac >>
  `¬HaveAArch32EL EL3` by (EVAL_TAC >> simp[wordsTheory.dimword_2]) >>
  `HaveAArch64 () a = {(Value T,a)}` by
    (simp (catch_eval_simps @ [HaveAArch64_def, IsFeatureImplemented_def]) >>
     simp[aslLemmasTheory.asl_features_v94_eq] >> EVAL_TAC) >>
  simp (catch_eval_simps @
    [ELUsingAArch32_def, IsSecureBelowEL3_def, HaveEL_def, SCR_GEN_read_def,
     ELStateUsingAArch32_def, ELStateUsingAArch32K_def]) >>
  simp (pairTheory.UNCURRY :: catch_eval_simps)
QED

Triviality catch_el2_enabled:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ⇒
  ∃b. EL2Enabled () a = {(Value b,a)}
Proof
  strip_tac >>
  `HaveAArch64 () a = {(Value T,a)} ∧ HaveSecureEL2Ext () a = {(Value T,a)}` by
    (simp (catch_eval_simps @ [HaveAArch64_def, HaveSecureEL2Ext_def, IsFeatureImplemented_def]) >>
     simp[aslLemmasTheory.asl_features_v94_eq] >> EVAL_TAC) >>
  simp (catch_eval_simps @ [EL2Enabled_def, IsSecureEL2Enabled_def, SCR_GEN_read_def,
                           HaveEL_def, catch_width_el3]) >>
  IF_CASES_TAC >> simp (catch_eval_simps @ [HaveEL_def, catch_width_el3])
QED

Triviality catch_rme:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ⇒
  HaveRME () a = {(Value F,a)}
Proof
  simp[armv9_typesTheory.FeatureImpl_ref_def, rme_disabled]
QED

Triviality entry_security_at_el_read:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ⇒
  branch_outcomes (SecurityStateAtEL el) a (λv z. z = a) (λe z. F)
Proof
  strip_tac >> drule catch_el2_enabled >> strip_tac >>
  drule catch_width_el3 >> strip_tac >>
  Cases_on `el = EL3`
  >- simp (catch_eval_simps @ [branch_outcomes_def, SecurityStateAtEL_def,
                              catch_rme, HaveEL_def]) >>
  Cases_on `el = EL2` >> Cases_on `b` >>
  simp (catch_eval_simps @ [branch_outcomes_def, SecurityStateAtEL_def,
    catch_rme, HaveEL_def, sail2_state_monadTheory.failS_def])
QED

Triviality entry_current_security_read:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ⇒
  branch_outcomes (CurrentSecurityState ()) a (λv z. z = a) (λe z. F)
Proof
  simp (catch_simps @ [CurrentSecurityState_def, entry_security_at_el_read])
QED

Triviality catch_edscr_read:
  branch_outcomes (EDSCR_read ()) a (λv z. z = a) (λe z. F)
Proof
  mp_tac edscr_read_status >> simp[branch_outcomes_def] >> metis_tac[]
QED

Triviality entry_halted_read:
  branch_outcomes (Halted ()) a (λv z. z = a) (λe z. F)
Proof
  simp_tac bool_ss (Halted_def :: catch_simps) >>
  irule catch_read_as >> simp[catch_edscr_read] >>
  gen_tac >> IF_CASES_TAC >> simp[catch_edscr_read]
QED

Triviality catch_double_lock_read:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ⇒
  branch_outcomes (DoubleLockStatus ()) a (λv z. z = a) (λe z. F)
Proof
  strip_tac >>
  `HaveDoubleLock () a = {(Value F, a)}` by
    (simp (catch_eval_simps @ [HaveDoubleLock_def, IsFeatureImplemented_def]) >>
     simp[aslLemmasTheory.asl_features_v94_eq] >> EVAL_TAC) >>
  simp (catch_eval_simps @ [DoubleLockStatus_def, branch_outcomes_def])
QED

Triviality catch_external_debug_read:
  branch_outcomes (ExternalInvasiveDebugEnabled ()) a (λv z. z = a) (λe z. F) ∧
  branch_outcomes (ExternalSecureInvasiveDebugEnabled ()) a (λv z. z = a) (λe z. F) ∧
  branch_outcomes (ExternalRootInvasiveDebugEnabled ()) a (λv z. z = a) (λe z. F) ∧
  branch_outcomes (ExternalRealmInvasiveDebugEnabled ()) a (λv z. z = a) (λe z. F)
Proof
  simp (catch_simps @ [HaveEL_def, ExternalInvasiveDebugEnabled_def,
    ExternalSecureInvasiveDebugEnabled_def, ExternalRootInvasiveDebugEnabled_def,
    ExternalRealmInvasiveDebugEnabled_def, HaveRME_def, HaveSecureEL2Ext_def,
    IsFeatureImplemented_def]) >> simp catch_simps
QED

Triviality catch_halting_allowed_read:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ⇒
  branch_outcomes (HaltingAllowed ()) a (λv z. z = a) (λe z. F)
Proof
  strip_tac >>
  simp_tac bool_ss [HaltingAllowed_def, sail2_concurrency_interfaceTheory.bind_def] >>
  irule catch_read_cont >> reverse conj_tac
  >- (simp_tac bool_ss (sail2_monadic_combinatorsTheory.or_boolM_def :: catch_simps) >>
      irule catch_read_as >> simp[entry_halted_read] >>
      simp[catch_double_lock_read]) >>
  simp[branch_outcomes_if, branch_outcomes_primitives] >>
  gen_tac >> disj2_tac >>
  irule catch_read_cont >> simp[entry_current_security_read] >>
  Cases >> simp[catch_external_debug_read]
QED

Triviality catch_return_bind:
  bindS (returnS v) k = k v
Proof
  simp[FUN_EQ_THM, sail2_state_monadTheory.bindS_def,
       sail2_state_monadTheory.returnS_def]
QED

Triviality exception_entry_catch_effect:
  (∀s. FeatureImpl_ref.read_from s.regstate = features_of asl_profile_v94 ∧
       (PSTATE_ref.read_from s.regstate).ProcState_nRW = 0w ∧
       (PSTATE_ref.read_from s.regstate).ProcState_EL ≠ EL0 ⇒
       branch_outcomes (Halt DebugHalt_ExceptionCatch) s (λu z. F)
         (λe z. ¬IsSEE e ∧ (IsExceptionTaken e ⇒
                (PSTATE_ref.read_from z.regstate).ProcState_EL =
                (PSTATE_ref.read_from s.regstate).ProcState_EL))) ∧
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ∧
  (PSTATE_ref.read_from a.regstate).ProcState_EL ≠ EL0 ⇒
  branch_outcomes (CheckExceptionCatch T) a
    (λu z. (PSTATE_ref.read_from z.regstate).ProcState_EL =
           (PSTATE_ref.read_from a.regstate).ProcState_EL)
    (λe z. ¬IsSEE e ∧ (IsExceptionTaken e ⇒
           (PSTATE_ref.read_from z.regstate).ProcState_EL =
           (PSTATE_ref.read_from a.regstate).ProcState_EL))
Proof
  strip_tac >>
  simp_tac bool_ss [CheckExceptionCatch_def, sail2_concurrency_interfaceTheory.bind_def,
    LET_THM, undefined_overrideTheory.undefined_bitvector0_def,
    undefined_overrideTheory.undefined_bool0_def, undefined_overrideTheory.undefined_int0_def,
    catch_return_bind] >>
  pure_once_rewrite_tac[branch_outcomes_bind] >>
  simp_tac bool_ss [branch_outcomes_primitives] >>
  irule catch_read_cont >> simp[entry_security_at_el_read] >>
  qx_gen_tac `ss` >>
  irule catch_read_cont >> simp[catch_halting_allowed_read] >>
  reverse Cases >- simp[branch_outcomes_primitives] >>
  simp_tac bool_ss [] >>
  irule catch_read_cont >> reverse conj_tac
  >- simp (catch_simps @ [HaveExtendedECDebugEvents_def, IsFeatureImplemented_def]) >>
  gen_tac >> BETA_TAC >> irule catch_read_cont >> reverse conj_tac
  >- (simp (catch_simps @ [EDECCR_read_def]) >> simp catch_simps) >>
  reverse Cases >- simp[branch_outcomes_primitives] >>
  first_x_assum (qspecl_then [`a`] mp_tac) >> simp[] >> strip_tac >>
  simp (catch_simps @ [Havev8p8Debug_def, IsFeatureImplemented_def,
                       armv9_typesTheory.EDESR_ref_def, armv9_typesTheory.PSTATE_ref_def]) >>
  fs[branch_outcomes_def, armv9_typesTheory.PSTATE_ref_def] >>
  disj2_tac >> first_assum ACCEPT_TAC
QED


val entry_base = [sail2_concurrency_interfaceTheory.bind_def, LET_THM,
  oneTheory.one_case_def, pairTheory.UNCURRY]
val entry_bool = [sail2_monadic_combinatorsTheory.and_boolM_def,
  sail2_monadic_combinatorsTheory.or_boolM_def]
val entry_prims = [branch_outcomes_primitives, branch_outcomes_assert]
val entry_simps = entry_base @ entry_bool @ entry_prims @
  [branch_outcomes_bind, branch_outcomes_if]

Triviality entry_seq:
  branch_outcomes m a mid reject ∧
  (∀v z. mid v z ⇒ branch_outcomes (k v) z normal thrown) ∧
  (∀e z. reject e z ⇒ thrown e z) ⇒
  branch_outcomes (bindS m k) a normal thrown
Proof
  simp[branch_outcomes_bind, branch_outcomes_def] >> metis_tac[]
QED

Triviality entry_read:
  branch_outcomes m a (λv z. z = a) reject ∧
  (∀v. branch_outcomes (k v) a normal thrown) ∧
  (∀e z. reject e z ⇒ thrown e z) ⇒
  branch_outcomes (bindS m k) a normal thrown
Proof
  simp[branch_outcomes_bind, branch_outcomes_def] >> metis_tac[]
QED

Triviality entry_safe_read:
  branch_outcomes m a (λv z. z = a) (λe z. F) ∧
  (∀v. branch_outcomes (k v) a normal thrown) ⇒
  branch_outcomes (bindS m k) a normal thrown
Proof
  simp[branch_outcomes_bind, branch_outcomes_def] >> metis_tac[]
QED

Triviality entry_at_return:
  m a = {(Value v,a)} ⇒
  (branch_outcomes m a normal thrown ⇔ normal v a)
Proof
  simp[branch_outcomes_def]
QED

Triviality entry_return_bind:
  bindS (returnS v) k = k v
Proof
  simp[FUN_EQ_THM, sail2_state_monadTheory.bindS_def,
       sail2_state_monadTheory.returnS_def]
QED

Triviality entry_bind_assoc:
  branch_outcomes (bindS (bindS m k) l) a normal thrown ⇔
  branch_outcomes (bindS m (λv. bindS (k v) l)) a normal thrown
Proof
  simp[branch_outcomes_bind, branch_outcomes_def] >> metis_tac[]
QED

Triviality entry_full_fields:
  arm64_asl_full a ⇒
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ∧
  (PSTATE_ref.read_from a.regstate).ProcState_EL = EL0 ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ∧
  get_EDSCR_Type_STATUS (EDSCR_ref.read_from a.regstate) = 2w
Proof
  Cases_on `EDSCR_ref.read_from a.regstate` >>
  fs[arm64_asl_full_def, arm64_asl_config_def, EL0_def,
    get_EDSCR_Type_STATUS_def, sail2_operators_mwordsTheory.subrange_vec_dec_def,
    sail2_valuesTheory.nat_of_int_def]
QED

Triviality entry_halted:
  get_EDSCR_Type_STATUS (EDSCR_ref.read_from a.regstate) = 2w ⇒
  branch_outcomes (Halted ()) a (λb z. b = F ∧ z = a) (λe z. F)
Proof
  strip_tac >>
  `branch_outcomes (EDSCR_read ()) a
    (λd z. z = a ∧ get_EDSCR_Type_STATUS d = 2w) (λe z. F)` by
      (mp_tac edscr_read_status >> simp[branch_outcomes_def] >> metis_tac[]) >>
  simp_tac bool_ss (entry_base @ entry_bool @ [Halted_def, entry_bind_assoc]) >>
  irule entry_seq >>
  qexistsl [`λd z. z = a ∧ get_EDSCR_Type_STATUS d = 2w`, `λe z. F`] >>
  simp[] >> rpt strip_tac >>
  simp[entry_return_bind] >>
  simp_tac bool_ss [entry_bind_assoc] >> irule entry_seq >>
  qexistsl [`λd z. z = a ∧ get_EDSCR_Type_STATUS d = 2w`, `λe z. F`] >>
  simp[entry_return_bind, branch_outcomes_primitives]
QED

Triviality entry_catch:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ∧
  (PSTATE_ref.read_from a.regstate).ProcState_EL ≠ EL0 ⇒
  branch_outcomes (CheckExceptionCatch T) a
    (λu z. (PSTATE_ref.read_from z.regstate).ProcState_EL =
           (PSTATE_ref.read_from a.regstate).ProcState_EL)
    (λe z. ¬IsSEE e ∧ (IsExceptionTaken e ⇒
           (PSTATE_ref.read_from z.regstate).ProcState_EL =
           (PSTATE_ref.read_from a.regstate).ProcState_EL))
Proof
  strip_tac >> irule exception_entry_catch_effect >> simp[] >>
  rpt strip_tac >> irule exception_catch_halt_effect >>
  simp[entry_getpsr_effect, entry_update_edscr_effect]
QED

Triviality entry_weaken_read:
  branch_outcomes m a (λv z. p v ∧ z = a) (λe z. F) ∧
  (∀v. p v ⇒ normal v a) ⇒ branch_outcomes m a normal thrown
Proof
  simp[branch_outcomes_def] >> metis_tac[]
QED

Triviality entry_zero_sve:
  arm64_asl_full a ⇒
  (branch_outcomes (MaybeZeroSVEUppers target) a normal thrown ⇔ normal () a)
Proof
  strip_tac >> irule entry_at_return >> simp[full_maybe_zero_sve_uppers]
QED

Triviality entry_host:
  arm64_asl_full a ⇒
  (branch_outcomes (IsInHost ()) a normal thrown ⇔ normal F a)
Proof
  strip_tac >> irule entry_at_return >> simp[full_is_not_host]
QED

Triviality entry_width_guard:
  target ≠ EL0 ⇒
  branch_outcomes
    (and_boolM
      (and_boolM (returnS (HaveEL target))
        (bindS (ELUsingAArch32 target) (λv. returnS (¬v))))
      (bindS (read_regS PSTATE_ref)
        (λp. returnS (lem$w2ui target ≥ lem$w2ui p.ProcState_EL)))) a
    (λb z. z = a) (λe z. F)
Proof
  strip_tac >> simp (entry_simps @ [HaveEL_def]) >>
  drule read_exception_level_width >> simp[branch_outcomes_def] >> metis_tac[]
QED

Triviality entry_test_cont:
  branch_outcomes m a (λv z. v = b ∧ z = a) (λe z. F) ∧
  branch_outcomes (k b) a normal thrown ⇒
  branch_outcomes (bindS m k) a normal thrown
Proof
  simp[branch_outcomes_bind, branch_outcomes_def] >> metis_tac[]
QED

Triviality entry_bits:
  access_list_dec (features_of asl_profile_v94) (num_of_Feature FEAT_AA64EL0) ∧
  ¬access_list_dec (features_of asl_profile_v94) (num_of_Feature FEAT_IESB) ∧
  ¬access_list_dec (features_of asl_profile_v94) (num_of_Feature FEAT_TME) ∧
  ¬access_list_dec (features_of asl_profile_v94) (num_of_Feature FEAT_BRBE) ∧
  ¬access_list_dec (features_of asl_profile_v94) (num_of_Feature FEAT_GCS) ∧
  ¬access_list_dec (features_of asl_profile_v94) (num_of_Feature FEAT_NV2) ∧
  access_list_dec (features_of asl_profile_v94) (num_of_Feature FEAT_BTI) ∧
  access_list_dec (features_of asl_profile_v94) (num_of_Feature FEAT_NMI) ∧
  access_list_dec (features_of asl_profile_v94) (num_of_Feature FEAT_UAO) ∧
  access_list_dec (features_of asl_profile_v94) (num_of_Feature FEAT_SSBS) ∧
  ¬access_list_dec (features_of asl_profile_v94) (num_of_Feature FEAT_MTE)
Proof
  simp[asl_features_v94_eq] >> EVAL_TAC
QED

val entry_features = [HaveIESB_def, HaveTME_def, HaveBRBExt_def, HaveGCS_def,
  HaveAArch64_def, IsFeatureImplemented_def, entry_bits]

Triviality entry_using_a64:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ⇒
  branch_outcomes (UsingAArch32 ()) a (λb z. b = F ∧ z = a) (λe z. F)
Proof
  strip_tac >> simp (UsingAArch32_def :: HaveAArch32_def :: entry_simps @ entry_features)
QED

Triviality entry_tme_guard:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ⇒
  branch_outcomes (and_boolM (HaveTME ()) m) a (λb z. b = F ∧ z = a) (λe z. F)
Proof
  strip_tac >> simp (entry_simps @ entry_features)
QED

Triviality entry_iesb_guard:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ⇒
  branch_outcomes (HaveIESB ()) a (λb z. b = F ∧ z = a) (λe z. F)
Proof
  strip_tac >> simp (entry_simps @ entry_features)
QED

Triviality entry_secure_below:
  branch_outcomes (IsSecureBelowEL3 ()) a (λv z. z = a) (λe z. F)
Proof
  simp (entry_simps @ [IsSecureBelowEL3_def, HaveEL_def, SCR_GEN_read_def,
    HaveAArch64_def, IsFeatureImplemented_def, undefined_overrideTheory.undefined_bitvector0_def]) >>
  simp entry_simps
QED

Triviality entry_any_width:
  branch_outcomes (ELUsingAArch32 el) a (λv z. z = a) (λe z. F)
Proof
  simp_tac bool_ss (ELUsingAArch32_def :: entry_base) >>
  irule entry_safe_read >> reverse conj_tac >- simp[entry_secure_below] >>
  gen_tac >>
  simp (entry_simps @ [ELStateUsingAArch32_def, ELStateUsingAArch32K_def,
    HaveEL_def, HaveAArch64_def, HaveSecureEL2Ext_def, HaveVirtHostExt_def,
    UNKNOWN_boolean_def, IsFeatureImplemented_def, undefined_overrideTheory.undefined_bool0_def])
QED

Triviality entry_full_el2:
  arm64_asl_full a ⇒
  (branch_outcomes (EL2Enabled ()) a normal thrown ⇔ normal T a)
Proof
  strip_tac >> irule entry_at_return >> simp[full_el2_enabled]
QED

val entry_step = pure_once_rewrite_tac[branch_outcomes_bind] >>
  asm_simp_tac bool_ss (entry_prims @
    [undefined_overrideTheory.undefined_bool0_def, pairTheory.FST, pairTheory.SND])

fun entry_test th = irule entry_test_cont >> qexists_tac `F` >>
  (conj_tac >- simp[th]) >> simp_tac bool_ss [entry_return_bind, pairTheory.SND]

Triviality entry_frame_cont:
  branch_outcomes m a (λ(u:unit) z. frame z) (λe z. F) ∧
  (∀z. frame z ⇒ branch_outcomes (k ()) z normal thrown) ⇒
  branch_outcomes (bindS m k) a normal thrown
Proof
  simp[branch_outcomes_bind, branch_outcomes_def, oneTheory.FORALL_ONE] >> metis_tac[]
QED

val entry_regs = [armv9_typesTheory.PSTATE_ref_def, armv9_typesTheory.FeatureImpl_ref_def]

fun entry_frame_stage effect =
  irule entry_frame_cont >>
  qexists_tac `λz. (PSTATE_ref.read_from z.regstate).ProcState_EL = target ∧
    (PSTATE_ref.read_from z.regstate).ProcState_nRW = 0w ∧
    FeatureImpl_ref.read_from z.regstate = features_of asl_profile_v94` >>
  BETA_TAC >> (reverse conj_tac >- effect) >> rpt strip_tac

val entry_frame_write = simp (entry_prims @ entry_regs) >> fs entry_regs

Triviality entry_spsr_write:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ∧
  (PSTATE_ref.read_from a.regstate).ProcState_EL = q ⇒
  branch_outcomes (SPSR_set 64 (psr:word64)) a
    (λu z. (PSTATE_ref.read_from z.regstate).ProcState_EL = q ∧
      (PSTATE_ref.read_from z.regstate).ProcState_nRW = 0w ∧
      FeatureImpl_ref.read_from z.regstate = features_of asl_profile_v94) (λe z. F)
Proof
  strip_tac >> simp_tac bool_ss (SPSR_set_def :: entry_base) >>
  entry_test entry_using_a64 >>
  simp (entry_simps @ [Unreachable_def]) >>
  fs (entry_regs @ [armv9_typesTheory.SPSR_EL1_ref_def,
    armv9_typesTheory.SPSR_EL2_ref_def, armv9_typesTheory.SPSR_EL3_ref_def])
QED

Triviality entry_elr_write:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ∧
  (PSTATE_ref.read_from a.regstate).ProcState_EL = q ⇒
  branch_outcomes (ELR_set__1 addr) a
    (λu z. (PSTATE_ref.read_from z.regstate).ProcState_EL = q ∧
      (PSTATE_ref.read_from z.regstate).ProcState_nRW = 0w ∧
      FeatureImpl_ref.read_from z.regstate = features_of asl_profile_v94) (λe z. F)
Proof
  strip_tac >> simp (entry_simps @ [ELR_set__1_def, ELR_set_def, Unreachable_def]) >>
  fs (entry_regs @ [armv9_typesTheory.ELR_EL1_ref_def,
    armv9_typesTheory.ELR_EL2_ref_def, armv9_typesTheory.ELR_EL3_ref_def])
QED

Triviality entry_sctlr_read:
  (PSTATE_ref.read_from a.regstate).ProcState_EL ≠ EL0 ⇒
  branch_outcomes (SCTLR_read__1 ()) a (λv z. z = a) (λe z. F)
Proof
  strip_tac >> simp (entry_simps @ [SCTLR_read__1_def, SCTLR_read_def,
    S1TranslationRegime__1_def, S1TranslationRegime_def, Unreachable_def,
    undefined_overrideTheory.undefined_bitvector0_def])
QED

Triviality entry_vbar_read:
  (PSTATE_ref.read_from a.regstate).ProcState_EL ≠ EL0 ⇒
  branch_outcomes (VBAR_read__1 ()) a (λv z. z = a) (λe z. F)
Proof
  strip_tac >> simp (entry_simps @ [VBAR_read__1_def, VBAR_read_def,
    S1TranslationRegime__1_def, S1TranslationRegime_def, Unreachable_def,
    undefined_overrideTheory.undefined_bitvector0_def])
QED

Triviality entry_width_value:
  el ≠ EL0 ⇒
  branch_outcomes (ELUsingAArch32 el) a (λv z. v = F ∧ z = a) (λe z. F)
Proof
  simp[branch_outcomes_def] >> metis_tac[SIMP_RULE (srw_ss()) [branch_outcomes_def]
    read_exception_level_width]
QED

val entry_feature_step =
  pure_once_rewrite_tac[branch_outcomes_bind] >>
  asm_simp_tac bool_ss (entry_base @ entry_features @
    [HaveFeatNMI_def, HaveUAOExt_def, HaveBTIExt_def, HaveSSBSExt_def, HaveMTEExt_def]) >>
  entry_step >> entry_step >>
  simp_tac bool_ss [entry_bits, entry_return_bind, branch_outcomes_primitives]

val entry_read_feature = pure_once_rewrite_tac[entry_bind_assoc] >> entry_step >>
  asm_simp_tac bool_ss [entry_bits, entry_return_bind]

Triviality entry_safe_use:
  branch_outcomes m a (λv z. z = a) (λe z. F) ∧ (∀v. normal v a) ⇒
  branch_outcomes m a normal thrown
Proof
  simp[branch_outcomes_def] >> metis_tac[]
QED

Triviality entry_el2_read:
  branch_outcomes (EL2Enabled ()) a (λv z. z = a) (λe z. F)
Proof
  `branch_outcomes (IsSecureEL2Enabled ()) a (λv z. z = a) (λe z. F)` by
    (simp (entry_simps @ [IsSecureEL2Enabled_def, HaveEL_def, HaveSecureEL2Ext_def,
       IsFeatureImplemented_def, entry_any_width])) >>
  simp (entry_simps @ [EL2Enabled_def, HaveEL_def, SCR_GEN_read_def, HaveAArch64_def,
     IsFeatureImplemented_def, undefined_overrideTheory.undefined_bitvector0_def])
QED

Triviality entry_host_read:
  branch_outcomes (ELIsInHost EL0) a (λv z. z = a) (λe z. F)
Proof
  simp (entry_simps @ [ELIsInHost_def, HaveVirtHostExt_def, IsFeatureImplemented_def,
    EL0_def, EL1_def, EL2_def, EL3_def, wordsTheory.dimword_2]) >>
  disj2_tac >> irule entry_safe_use >> simp[entry_any_width, entry_el2_read]
QED

Triviality entry_select_frame:
  ∀frame. (∀z. frame z ⇒ branch_outcomes (bindS (f ()) k) z normal thrown) ∧
  branch_outcomes test a (λv z. z = a) (λe z. F) ∧
  (∀b. branch_outcomes (m b) a (λ(u:unit) z. frame z) (λe z. F)) ⇒
  branch_outcomes (bindS test (λb. bindS (bindS (m b) f) k)) a normal thrown
Proof
  simp[branch_outcomes_bind, branch_outcomes_def, oneTheory.FORALL_ONE] >> metis_tac[]
QED

Triviality entry_branch_end:
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ∧
  (PSTATE_ref.read_from a.regstate).ProcState_EL = q ∧ q ≠ EL0 ⇒
  branch_outcomes
    (bindS (bindS (bindS (BranchTo (addr:word64) BranchType_EXCEPTION F)
                (λu. CheckExceptionCatch T)) (λu. returnS ()))
                (λu. EndOfInstruction ())) a
    (λu z. F) (λe z. ¬IsSEE e ∧ (IsExceptionTaken e ⇒
      (PSTATE_ref.read_from z.regstate).ProcState_EL = q))
Proof
  strip_tac >>
  `branch_outcomes (BranchTo (addr:word64) BranchType_EXCEPTION F) a
     (λu z. (PSTATE_ref.read_from z.regstate).ProcState_EL =
              (PSTATE_ref.read_from a.regstate).ProcState_EL ∧
            (PSTATE_ref.read_from z.regstate).ProcState_nRW = 0w ∧
            FeatureImpl_ref.read_from z.regstate = features_of asl_profile_v94)
     (λe z. ¬IsSEE e ∧ ¬IsExceptionTaken e)` by (irule exception_branch_effect >> simp[]) >>
  simp (entry_simps @ [EndOfInstruction_def, IsSEE_def, IsExceptionTaken_def]) >>
  fs[branch_outcomes_def, IsSEE_def, IsExceptionTaken_def] >>
  rpt strip_tac >>
  `branch_outcomes (CheckExceptionCatch T) z
     (λu w. (PSTATE_ref.read_from w.regstate).ProcState_EL =
             (PSTATE_ref.read_from z.regstate).ProcState_EL)
     (λe w. ¬IsSEE e ∧ (IsExceptionTaken e ⇒
       (PSTATE_ref.read_from w.regstate).ProcState_EL =
       (PSTATE_ref.read_from z.regstate).ProcState_EL))` by
       (irule entry_catch >> metis_tac[]) >>
  fs[branch_outcomes_def, IsSEE_def, IsExceptionTaken_def] >> metis_tac[]
QED

Theorem take_exception_effect:
  arm64_asl_full a ∧ target ≠ EL0 ⇒
  branch_outcomes (AArch64_TakeException target exinfo preferred offset) a
    (λu z. F)
    (λe z. ¬IsSEE e ∧ (IsExceptionTaken e ⇒
           (PSTATE_ref.read_from z.regstate).ProcState_EL = target))
Proof
  strip_tac >> drule entry_full_fields >> strip_tac >>
  simp_tac bool_ss (AArch64_TakeException_def :: entry_base) >>
  irule entry_safe_read >> reverse conj_tac >- simp[entry_width_guard] >>
  gen_tac >> BETA_TAC >> pure_once_rewrite_tac[entry_bind_assoc] >>
  pure_once_rewrite_tac[branch_outcomes_bind] >> simp_tac bool_ss entry_prims >>
  strip_tac >> irule entry_test_cont >> qexists_tac `F` >>
  conj_tac >- (irule entry_halted >> simp[]) >>
  simp_tac bool_ss [] >>
  ntac 2 entry_step >> entry_test entry_iesb_guard >>
  entry_test entry_tme_guard >> entry_test entry_using_a64 >>
  pure_once_rewrite_tac[entry_bind_assoc] >>
  simp_tac bool_ss (entry_return_bind :: entry_bool @ entry_base) >>
  pure_once_rewrite_tac[branch_outcomes_bind] >>
  asm_simp_tac bool_ss [entry_zero_sve] >>
  entry_step >>
  irule entry_safe_read >> reverse conj_tac
  >- (simp (entry_simps @ [entry_full_el2, entry_host, entry_any_width,
         undefined_overrideTheory.undefined_bool0_def]) >>
      rpt strip_tac >> irule entry_weaken_read >> qexists_tac `λv. T` >>
      simp[entry_any_width]) >>
  gen_tac >> BETA_TAC >>
  irule entry_read >> reverse conj_tac
  >- (qexists_tac `λe z. ¬IsSEE e ∧ ¬IsExceptionTaken e` >>
      reverse conj_tac >- (irule entry_getpsr_effect >> simp[]) >> simp[]) >>
  gen_tac >> BETA_TAC >>
  simp_tac bool_ss (entry_return_bind :: entry_bool @ entry_base) >>
  ntac 2 (pure_once_rewrite_tac[entry_bind_assoc]) >>
  entry_step >>
  `EL0 ≠ EL1` by simp[EL0_def, EL1_def, wordsTheory.dimword_2] >>
  asm_simp_tac bool_ss [entry_return_bind] >>
  pure_once_rewrite_tac[entry_bind_assoc] >>
  pure_once_rewrite_tac[branch_outcomes_bind] >>
  asm_simp_tac bool_ss (HaveBTIExt_def :: entry_features @ entry_base) >>
  entry_step >> entry_step >>
  simp_tac bool_ss [entry_return_bind] >>
  ntac 2 (pure_once_rewrite_tac[entry_bind_assoc]) >>
  entry_step >> entry_step >>
  simp_tac bool_ss [entry_bits, entry_return_bind] >>
  pure_once_rewrite_tac[entry_bind_assoc] >> entry_test entry_using_a64 >>
  irule entry_safe_read >> reverse conj_tac
  >- simp (entry_simps @ [ConstrainUnpredictableBool_def, UNKNOWN_boolean_def,
                         undefined_overrideTheory.undefined_bool0_def]) >>
  gen_tac >> BETA_TAC >>
  ntac 2 (pure_once_rewrite_tac[entry_bind_assoc]) >>
  pure_once_rewrite_tac[branch_outcomes_bind] >>
  asm_simp_tac bool_ss (HaveNV2Ext_def :: entry_features @ entry_base) >>
  entry_step >> entry_step >>
  asm_simp_tac bool_ss (entry_bits :: entry_return_bind :: entry_prims) >>
  pure_once_rewrite_tac[entry_bind_assoc] >>
  irule entry_frame_cont >>
  qexists_tac `λz. FeatureImpl_ref.read_from z.regstate = features_of asl_profile_v94` >>
  reverse conj_tac
  >- (simp[branch_outcomes_if, branch_outcomes_primitives] >> rpt strip_tac >>
      drule_all entry_report_preserves >> simp[branch_outcomes_def] >> metis_tac[]) >>
  BETA_TAC >> rpt strip_tac >>
  entry_step >> entry_step >>
  asm_simp_tac bool_ss [entry_bits, entry_return_bind, entry_bind_assoc] >>
  entry_step >> entry_step >>
  asm_simp_tac bool_ss [entry_bits, entry_return_bind, entry_bind_assoc] >>
  entry_step >>
  pure_once_rewrite_tac[entry_bind_assoc] >> entry_step >> entry_step >>
  pure_once_rewrite_tac[entry_bind_assoc] >> entry_frame_stage entry_frame_write >>
  simp_tac bool_ss entry_prims >>
  ntac 2 (pure_once_rewrite_tac[entry_bind_assoc]) >>
  entry_frame_stage entry_frame_write >>
  entry_frame_stage (irule entry_spsr_write >> simp[]) >>
  entry_frame_stage (irule entry_elr_write >> simp[]) >>
  entry_step >> pure_once_rewrite_tac[entry_bind_assoc] >>
  entry_frame_stage entry_frame_write >>
  pure_once_rewrite_tac[entry_bind_assoc] >> entry_feature_step >>
  pure_once_rewrite_tac[entry_bind_assoc] >> entry_test entry_width_value >>
  simp_tac bool_ss entry_prims >>
  entry_frame_stage
    (entry_step >> irule entry_safe_read >> reverse conj_tac >- simp[entry_sctlr_read] >>
     gen_tac >> BETA_TAC >> entry_frame_write) >>
  entry_step >>
  ntac 4 (pure_once_rewrite_tac[entry_bind_assoc] >>
          entry_frame_stage entry_frame_write >> entry_step) >>
  ntac 2 (pure_once_rewrite_tac[entry_bind_assoc]) >>
  simp_tac bool_ss [entry_return_bind] >>
  entry_frame_stage entry_frame_write >>
  ho_match_mp_tac (Q.ISPEC
    `λ(z:regstate sequential_state). (PSTATE_ref.read_from z.regstate).ProcState_EL = target ∧
      (PSTATE_ref.read_from z.regstate).ProcState_nRW = 0w ∧
      FeatureImpl_ref.read_from z.regstate = features_of asl_profile_v94`
    entry_select_frame) >>
  BETA_TAC >> reverse (rpt conj_tac)
  >- (Cases >> simp entry_simps >> fs entry_regs)
  >- (simp (HavePANExt_def :: IsFeatureImplemented_def :: entry_simps) >>
      Cases_on `target = EL1` >> simp[entry_sctlr_read] >>
      rpt strip_tac >> irule entry_safe_use >> simp[entry_host_read] >>
      irule entry_sctlr_read >> fs[EL0_def, EL2_def, wordsTheory.dimword_2]) >>
  rpt strip_tac >>
  ntac 2 (entry_read_feature >> pure_once_rewrite_tac[entry_bind_assoc] >>
          entry_frame_stage (simp entry_simps >> fs entry_regs)) >>
  entry_read_feature >> pure_once_rewrite_tac[entry_bind_assoc] >>
  entry_frame_stage
    (entry_step >> irule entry_safe_read >> reverse conj_tac >- simp[entry_sctlr_read] >>
     gen_tac >> BETA_TAC >> entry_frame_write) >>
  entry_read_feature >>
  irule entry_safe_read >> reverse conj_tac >- simp[entry_vbar_read] >>
  gen_tac >> BETA_TAC >> irule entry_branch_end >> simp[]
QED
