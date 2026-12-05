Theory aslCompleteCommon
Ancestors aslStep aslCompleteBranchEffects aslCompleteBranchRejection arm64Asl
Libs aslEvalLib dep_rewrite wordsLib

Definition asl_decode_progress_def:
  asl_decode_progress res ⇔
    res = Value () ∨
    ∃e. res = Ex (Throw e) ∧ (IsSEE e ∨ IsExceptionTaken e)
End

(* Each dispatch clause tests the word, then reads SEE and records the
   selected clause's number before entering its own decoder. *)
Theorem asl_decode_clause_at_see:
  bindS
    (and_boolM (returnS matches)
       (bindS (read_regS SEE_ref) (λn. returnS (n < see))))
    (λselected. if selected then bindS (write_regS SEE_ref see) body else rest) a =
  if matches ∧ SEE_ref.read_from a.regstate < see then body () (a with regstate := SEE_ref.write_to see a.regstate)
  else rest a
Proof
  Cases_on `matches` >> Cases_on `SEE_ref.read_from a.regstate < see` >>
  simp[sail2_monadic_combinatorsTheory.and_boolM_def,
       sail2_concurrency_interfaceTheory.bind_def,
       sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.read_regS_def,
       sail2_state_monadTheory.write_regS_def, sail2_state_monadTheory.readS_def,
       sail2_state_monadTheory.updateS_def, sail2_state_monadTheory.returnS_def,
       pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY]
QED

Theorem asl_decode_clause:
  SEE_ref.read_from a.regstate = -1 ∧ -1 < see ⇒
  bindS
    (and_boolM (returnS matches)
       (bindS (read_regS SEE_ref) (λseen. returnS (seen < see))))
    (λselected. if selected then bindS (write_regS SEE_ref see) body else rest) a =
  if matches then body () (a with regstate := SEE_ref.write_to see a.regstate)
  else rest a
Proof
  simp[asl_decode_clause_at_see]
QED

Theorem full_write_see:
  arm64_asl_full asl ⇒
  arm64_asl_full (asl with regstate := SEE_ref.write_to see asl.regstate)
Proof
  simp (armv9_typesTheory.SEE_ref_def :: aslEvalLib.rel_simps)
QED

Triviality try_catch_outcome:
  (r, t) ∈ try_catchS m handler a ⇔
  ((r, t) ∈ m a ∧ (∀e. r ≠ Ex (Throw e))) ∨
  ∃e z. (Ex (Throw e), z) ∈ m a ∧ (r, t) ∈ handler e z
Proof
  simp[sail2_state_monadTheory.try_catchS_def, pred_setTheory.IN_BIGUNION_IMAGE] >>
  eq_tac >> rpt strip_tac
  >- (PairCases_on `x` >> Cases_on `x0` >>
      gvs[sail2_state_monadTheory.returnS_def] >>
      Cases_on `e` >> gvs[] >> metis_tac[])
  >- (qexists_tac `(r,t)` >> Cases_on `r` >>
      gvs[sail2_state_monadTheory.returnS_def] >> Cases_on `e` >> gvs[]) >>
  qexists_tac `(Ex (Throw e),z)` >> simp[]
QED

Triviality in_bind_value:
  (Value v, t) ∈ bindS m k a ⇔ ∃u z. (Value u, z) ∈ m a ∧ (Value v, t) ∈ k u z
Proof
  simp[in_branch_bind]
QED

Triviality halted_preserves_state:
  (r, t) ∈ Halted () a ⇒ t = a
Proof
  simp[halted_status]
QED

Triviality exception_catch_value:
  (Value (), t) ∈
    (if IsExceptionTaken e then
       bindS (read_regS PSTATE_ref) (λp.
       bindS (Halted ()) (λhalted.
       bindS (read_regS BranchTaken_ref) (λtaken.
         if p.ProcState_EL = EL0 ∧ ¬halted ∧ ¬taken then returnS ()
         else throwS e)))
     else throwS e) a ⇒
   IsExceptionTaken e ∧ (PSTATE_ref.read_from a.regstate).ProcState_EL = EL0 ∧
   (Value F, a) ∈ Halted () a ∧ ¬BranchTaken_ref.read_from a.regstate
Proof
  Cases_on `IsExceptionTaken e` >>
  simp [in_bind_value, sail2_state_monadTheory.throwS_def, sail2_state_monadTheory.read_regS_def,
        sail2_state_monadTheory.readS_def, sail2_state_monadTheory.returnS_def] >>
  strip_tac >> drule halted_preserves_state >>
  strip_tac >> gvs[] >>
  Cases_on `(PSTATE_ref.read_from a.regstate).ProcState_EL = EL0 ∧ ¬halted ∧
             ¬BranchTaken_ref.read_from a.regstate` >>
  gvs[sail2_state_monadTheory.throwS_def]
QED

Theorem decode_execute_progress:
  arm64_asl_config asl ∧ (Value (),t) ∈ asl_execute w asl ⇒
  ∃r z. (r,z) ∈ DecodeA64 (w2ui (PC_ref.read_from asl.regstate)) w asl ∧
    (r = Value () ∨
     ∃e. r = Ex (Throw e) ∧
       ((IsSEE e ∧
         ∃retry post. (retry,post) ∈ ExecuteA64 w z ∧ asl_decode_progress retry) ∨
        (IsExceptionTaken e ∧ (PSTATE_ref.read_from z.regstate).ProcState_EL = EL0 ∧
         (Value F,z) ∈ Halted () z ∧ ¬BranchTaken_ref.read_from z.regstate)))
Proof
  strip_tac >>
  qpat_x_assum `(_,_) ∈ asl_execute _ _` mp_tac >>
  rewrite_tac [asl_execute_def, armv9_p32Theory.DecodeExecute_def,
               armv9_p32Theory.TryDecodeExecute_def, sail2_concurrency_interfaceTheory.try_catch_def] >>
  simp [try_catch_outcome] >>
  DEP_REWRITE_TAC [asl_execute_decode_config] >>
  asm_rewrite_tac [] >>
  rpt strip_tac
  >- (map_every qexists_tac [`Value ()`, `t`] >> simp[])
  >- (Cases_on `IsSEE e` >> gvs[sail2_state_monadTheory.throwS_def] >>
      map_every qexists_tac [`Ex (Throw e)`, `z`] >>
      simp[] >> disj1_tac >> map_every qexists_tac [`Value ()`,`t`] >>
      simp[asl_decode_progress_def]) >>
  Cases_on `IsSEE e` >> gvs[sail2_state_monadTheory.throwS_def]
  >- (map_every qexists_tac [`Ex (Throw e)`, `z'`] >> simp[] >>
      drule_then strip_assume_tac exception_catch_value >>
      disj1_tac >> map_every qexists_tac [`Ex (Throw exn)`,`z`] >>
      simp[asl_decode_progress_def]) >>
  drule_then strip_assume_tac exception_catch_value >>
  map_every qexists_tac [`Ex (Throw e)`, `z`] >> simp[]
QED

Theorem undefined_image_rejects_progress:
  IMAGE FST results = {Ex (Throw (Error_Undefined ()))} ∧
  asl_decode_progress res ⇒ (res, z) ∉ results
Proof
  rpt strip_tac >>
  `res ∈ IMAGE FST results` by
    (simp[pred_setTheory.IN_IMAGE] >> qexists_tac `(res,z)` >> simp[]) >>
  qpat_x_assum `IMAGE FST results = _`
    (fn th => qpat_x_assum `res ∈ IMAGE FST results` (mp_tac o PURE_REWRITE_RULE [th])) >>
  simp ([asl_decode_progress_def, armv9_p1Theory.IsSEE_def, armv9_p1Theory.IsExceptionTaken_def]) >>
  strip_tac >> gvs ([asl_decode_progress_def, armv9_p1Theory.IsSEE_def, armv9_p1Theory.IsExceptionTaken_def])
QED

Definition branch_decode_progress_def:
  branch_decode_progress w res z ⇔
    res = Value () ∨
    ∃e. res = Ex (Throw e) ∧
      ((IsSEE e ∧ ∃retry post. (retry,post) ∈ ExecuteA64 w z ∧ asl_decode_progress retry) ∨
       (IsExceptionTaken e ∧ (PSTATE_ref.read_from z.regstate).ProcState_EL = EL0 ∧
        (Value F,z) ∈ Halted () z ∧ ¬BranchTaken_ref.read_from z.regstate))
End

Theorem reject_branch_outcome:
  branch_decode_progress w res z ⇒
  branch_outcomes m a (λu z. F) branch_exception_rejected ⇒ (res,z) ∉ m a
Proof
  simp[branch_outcomes_def, branch_exception_rejected_def,
       branch_decode_progress_def, halted_status] >>
  metis_tac[]
QED

Triviality refresh_witness_identity:
  a.regstate.bool_reg "__BranchTaken" = F ∧ a.regstate.int_reg "SEE" = -1 ⇒
  a with regstate :=
    a.regstate with <|
      bool_reg := a.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
      int_reg := a.regstate.int_reg⦇"SEE" ↦ -1⦈|> = a
Proof
  strip_tac >>
  `a.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈ = a.regstate.bool_reg` by
    (simp[FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw[]) >>
  `a.regstate.int_reg⦇"SEE" ↦ -1⦈ = a.regstate.int_reg` by
    (simp[FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> rw[]) >>
  simp[]
QED

Theorem asl_execute_witness_step:
  state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
  fetch functional_storage s = w ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ SEE_ref.read_from a.regstate = -1 ∧
  (Value (),z) ∈ asl_execute w a ⇒
  ∃t. (Value (),t) ∈ arm64_asl_next a
Proof
  strip_tac >>
  SUBGOAL_THEN ``state_rel s a ∧ (arm64_asl_ok a ∨ arm64_asl_full a) ∧ s.pc && 3w = 0w``
    (SUBST1_TAC o MATCH_MP asl_next_fetch_profiles) >- fs[] >>
  `a.regstate.bool_reg "__BranchTaken" = F ∧ a.regstate.int_reg "SEE" = -1` by
    fs[armv9_typesTheory.SEE_ref_def, armv9_typesTheory.BranchTaken_ref_def] >>
  simp[refresh_witness_identity, sail2_state_monadTheory.seqS_def,
       sail2_state_monadTheory.bindS_def, pred_setTheory.IN_BIGUNION_IMAGE] >>
  Cases_on `BranchTaken_ref.read_from z.regstate`
  >- (qexists_tac `z` >> qexists_tac `(Value (),z)` >>
      simp[sail2_state_monadTheory.read_regS_def, sail2_state_monadTheory.readS_def,
           sail2_state_monadTheory.returnS_def, pred_setTheory.BIGUNION_INSERT,
           pred_setTheory.BIGUNION_EMPTY]) >>
  qexists_tac `z with regstate := PC_ref.write_to (s.pc + 4w) z.regstate` >>
  qexists_tac `(Value (),z)` >>
  simp[sail2_state_monadTheory.read_regS_def, sail2_state_monadTheory.readS_def,
       sail2_state_monadTheory.returnS_def, pred_setTheory.BIGUNION_INSERT,
       pred_setTheory.BIGUNION_EMPTY, sail2_state_monadTheory.write_regS_def,
       sail2_state_monadTheory.updateS_def]
QED

Theorem asl_execute_of_decode_value:
  arm64_asl_config a ∧
  (Value (),t) ∈ DecodeA64 (w2ui (PC_ref.read_from a.regstate)) w a ⇒
  (Value (),t) ∈ asl_execute w a
Proof
  strip_tac >>
  rewrite_tac [asl_execute_def, armv9_p32Theory.DecodeExecute_def,
               armv9_p32Theory.TryDecodeExecute_def, sail2_concurrency_interfaceTheory.try_catch_def,
               sail2_state_monadTheory.try_catchS_def] >>
  simp[pred_setTheory.IN_BIGUNION_IMAGE] >>
  qexists_tac `(Value (),t)` >>
  simp[sail2_state_monadTheory.returnS_def, pairTheory.UNCURRY] >>
  qexists_tac `(Value (),t)` >>
  simp[sail2_state_monadTheory.returnS_def, pairTheory.UNCURRY, asl_execute_decode_config]
QED

Theorem asl_execute_of_see_retry_value:
  arm64_asl_config a ∧
  (Ex (Throw e), z) ∈ DecodeA64 (w2ui (PC_ref.read_from a.regstate)) w a ∧
  IsSEE e ∧ (Value (),t) ∈ ExecuteA64 w z ⇒
  (Value (),t) ∈ asl_execute w a
Proof
  strip_tac >>
  PURE_REWRITE_TAC [asl_execute_def, armv9_p32Theory.DecodeExecute_def,
    armv9_p32Theory.TryDecodeExecute_def, sail2_concurrency_interfaceTheory.try_catch_def,
    try_catch_outcome] >>
  simp_tac (srw_ss()) [] >>
  metis_tac[asl_execute_decode_config]
QED

Theorem undefined_not_progress:
  asl_decode_progress res ⇒ res ≠ Ex (Throw (Error_Undefined ()))
Proof
  simp[asl_decode_progress_def, armv9_p1Theory.IsSEE_def,
       armv9_p1Theory.IsExceptionTaken_def] >>
  rpt strip_tac >> gvs[armv9_p1Theory.IsSEE_def, armv9_p1Theory.IsExceptionTaken_def]
QED

Theorem asl_load_store_feature_read:
  arm64_asl_full a ⇒
  IsFeatureImplemented feature a =
    {(Value (access_list_dec (features_of asl_profile_v94) (num_of_Feature feature)),a)}
Proof
  strip_tac >>
  `FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94` by
    fs[arm64_asl_full_def] >>
  asm_simp_tac (srw_ss()) [armv9_p1Theory.IsFeatureImplemented_def,
    sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.bindS_def,
    sail2_state_monadTheory.read_regS_def, sail2_state_monadTheory.readS_def,
    sail2_state_monadTheory.returnS_def]
QED
