Theory aslCompleteBranchRejection
Ancestors aslCompleteBranchEffects aslCompleteBranchExceptionEntry aslLemmas arm64Asl armv9_p31
Libs aslEvalLib intLib wordsLib

fun branch_exec_with cmp rounds goal =
  let
    val previous_cmp = !aslEvalLib.exec_compset
    val previous_rounds = !aslEvalLib.rounds_per_step
    fun restore () =
      (aslEvalLib.exec_compset := previous_cmp;
       aslEvalLib.rounds_per_step := previous_rounds)
  in
    aslEvalLib.exec_compset := cmp;
    aslEvalLib.rounds_per_step := rounds;
    Portable.finally restore
      (aslEvalLib.exec_step_tac (rand o hd o fst o strip_imp)) goal
  end

val caller_cmp = aslEvalLib.exec_cmp_with [``AArch64_TakeException``, ``EL2Enabled``] I
val caller_exec = branch_exec_with caller_cmp 4
val breakpoint_exec = branch_exec_with caller_cmp 2
val trap_state_facts =
  `a.regstate.vector_259_bool_reg "FeatureImpl" = features_of asl_profile_v94` by
    fs[arm64_asl_full_def, armv9_typesTheory.FeatureImpl_ref_def] >>
  `(a.regstate.ProcState_reg "PSTATE").ProcState_EL = 0w` by
    fs[arm64_asl_full_def, arm64_asl_config_def, armv9_typesTheory.PSTATE_ref_def] >>
  `EL2Enabled () a = {(Value T,a)}` by simp[full_el2_enabled] >>
  rule_assum_tac (PURE_REWRITE_RULE [asl_features_v94_eq])


val find_exception_entry =
  qpat_assum `(_,_) ∈ AArch64_TakeException _ _ _ _ _`
    (fn th =>
      let val args = snd (strip_comb (rand (concl th)))
      in MAP_EVERY EXISTS_TAC (List.take(args,4)) >> simp[armv9_p1Theory.EL0_def] end)

Triviality branch_target_entry:
  arm64_asl_full a ∧ (r,z) ∈ AArch64_BranchTargetException va a ⇒
  ∃target record preferred offset.
    target ≠ EL0 ∧ (r,z) ∈ AArch64_TakeException target record preferred offset a
Proof
  strip_tac >> trap_state_facts >>
  Cases_on `((27 >< 27) (a.regstate.bitvector_64_reg "HCR_EL2") : word1) = 1w` >>
  qpat_x_assum `(_,_) ∈ AArch64_BranchTargetException va a` mp_tac >>
  caller_exec >> caller_exec >> caller_exec >>
  caller_exec >> caller_exec >> caller_exec >>
  caller_exec >> caller_exec >> caller_exec >>
  caller_exec >> caller_exec >> caller_exec >>
  caller_exec >> caller_exec >> caller_exec >>
  caller_exec >> caller_exec >> caller_exec >>
  caller_exec >> caller_exec >> caller_exec >>
  caller_exec >> caller_exec >> caller_exec >>
  caller_exec >> caller_exec >> caller_exec >>
  caller_exec >> caller_exec >> caller_exec >>
  strip_tac >>
  find_exception_entry
QED

Triviality breakpoint_entry:
  arm64_asl_full a ∧ (r,z) ∈ AArch64_SoftwareBreakpoint imm a ⇒
  ∃target record preferred offset.
    target ≠ EL0 ∧ (r,z) ∈ AArch64_TakeException target record preferred offset a
Proof
  strip_tac >> trap_state_facts >>
  qpat_x_assum `(_,_) ∈ AArch64_SoftwareBreakpoint imm a` mp_tac >>
  ASM_CASES_TAC ``((27 >< 27) (a.regstate.bitvector_64_reg "HCR_EL2") : word1) = 1w``
  >- (
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    strip_tac >> find_exception_entry) >>
  ASM_CASES_TAC ``((8 >< 8) (a.regstate.bitvector_64_reg "MDCR_EL2") : word1) = 1w``
  >- (
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    strip_tac >> find_exception_entry) >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
    breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
  strip_tac >> find_exception_entry
QED

Triviality system_trap_entry:
  arm64_asl_full a ∧ (r,z) ∈ AArch64_SystemAccessTrap EL2 24 a ⇒
  ∃target record preferred offset.
    target ≠ EL0 ∧ (r,z) ∈ AArch64_TakeException target record preferred offset a
Proof
  strip_tac >> trap_state_facts >>
  qpat_x_assum `(_,_) ∈ AArch64_SystemAccessTrap EL2 24 a` mp_tac >>
  breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
  breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
  breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
  breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
  breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
  breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
  breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
  breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
  breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
  breakpoint_exec >> breakpoint_exec >> breakpoint_exec >>
  strip_tac >>
  find_exception_entry
QED

val prove_svc_entry =
  qpat_assum `(_,_) ∈ AArch64_TakeException _ _ _ _ _`
    (fn th =>
       let val args = snd (strip_comb (rand (concl th)))
       in MAP_EVERY EXISTS_TAC (List.take (tl args,3)) >>
          simp[armv9_p1Theory.EL2_def] end)

val svc_exec = branch_exec_with
  (aslEvalLib.exec_cmp_with [``AArch64_TakeException``, ``SSAdvance``, ``EL2Enabled``,
    ``NextInstrAddr``, ``ExceptionSyndrome``] I) 1
val svc_trap_exec = branch_exec_with
  (aslEvalLib.exec_cmp_with [``AArch64_TakeException``, ``ELUsingAArch32``, ``EL2Enabled``,
    ``ThisInstrAddr``, ``ExceptionSyndrome``] I) 1
val full_regs = [arm64_asl_full_def, arm64_asl_config_def,
  armv9_typesTheory.PSTATE_ref_def, armv9_typesTheory.FeatureImpl_ref_def,
  armv9_typesTheory.SCTLR_EL1_ref_def, armv9_typesTheory.CPACR_EL1_ref_def,
  armv9_typesTheory.CPTR_EL2_ref_def, armv9_typesTheory.CPTR_EL3_ref_def,
  armv9_typesTheory.TCR_EL1_ref_def, armv9_typesTheory.EDSCR_ref_def,
  armv9_typesTheory.SCR_EL3_ref_def, armv9_typesTheory.MPAM3_EL3_ref_def,
  armv9_typesTheory.MPAM2_EL2_ref_def, armv9_typesTheory.SPESampleInFlight_ref_def,
  armv9_typesTheory.max_implemented_smeveclen_ref_def, armv9_typesTheory.ZCR_EL3_ref_def,
  armv9_typesTheory.FPCR_ref_def, armv9_typesTheory.HCR_EL2_ref_def,
  combinTheory.APPLY_UPDATE_THM]

Triviality full_write_single_step:
  arm64_asl_full
    (a with regstate := PSTATE_ref.write_to
       ((PSTATE_ref.read_from a.regstate) with ProcState_SS := ss) a.regstate) ⇔
  arm64_asl_full a
Proof
  simp full_regs
QED

Triviality full_debug_target:
  arm64_asl_full a ⇒
  ∃target. DebugTarget () a = {(Value target,a)} ∧
           (target = EL1 ∨ target = EL2)
Proof
  strip_tac >>
  `(a.regstate.ProcState_reg "PSTATE").ProcState_EL = 0w` by fs full_regs >>
  `EL2Enabled () a = {(Value T,a)}` by simp[full_el2_enabled] >>
  ASM_CASES_TAC ``((8 >< 8) (a.regstate.bitvector_64_reg "MDCR_EL2") : word1) = 1w``
  >- (
    aslEvalLib.EXEC_AT_TAC ``DebugTarget () a`` [] >>
    simp[armv9_p1Theory.EL1_def,armv9_p1Theory.EL2_def]) >>
  Cases_on `((27 >< 27) (a.regstate.bitvector_64_reg "HCR_EL2") : word1) = 1w` >>
  aslEvalLib.EXEC_AT_TAC ``DebugTarget () a`` [] >>
  simp[armv9_p1Theory.EL1_def,armv9_p1Theory.EL2_def]
QED

Triviality el1_el2_aarch64:
  arm64_asl_full a ∧ (target = EL1 ∨ target = EL2) ⇒
  ELUsingAArch32 target a = {(Value F,a)}
Proof
  strip_tac >> gvs[] >>
  aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >>
  simp[]
QED

Triviality ss_advance_full:
  arm64_asl_full a ⇒
  ∃s. SSAdvance () a = {(Value (),s)} ∧ arm64_asl_full s ∧
      s.regstate.bitvector_64_reg "HCR_EL2" = a.regstate.bitvector_64_reg "HCR_EL2"
Proof
  strip_tac >>
  drule_then strip_assume_tac full_debug_target >>
  `ELUsingAArch32 target a = {(Value F,a)}` by metis_tac[el1_el2_aarch64] >>
  simp_tac bool_ss [armv9_p7Theory.SSAdvance_def,
    sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.bindS_def,
    sail2_monadic_combinatorsTheory.and_boolM_def] >>
  gvs[] >>
  simp[sail2_state_monadTheory.bindS_def,
       sail2_state_monadTheory.read_regS_def, sail2_state_monadTheory.readS_def,
       sail2_state_monadTheory.returnS_def, sail2_state_monadTheory.write_regS_def,
       sail2_state_monadTheory.updateS_def,
       pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY] >>
  Cases_on `get_MDSCR_EL1_Type_SS (MDSCR_EL1_ref.read_from a.regstate) = 1w` >>
  Cases_on `(PSTATE_ref.read_from a.regstate).ProcState_SS = 1w` >>
  asm_simp_tac (srw_ss()) [sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def,
            pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY] >>
  asm_simp_tac (srw_ss()) [sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def,
            pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY,
            full_write_single_step, armv9_typesTheory.PSTATE_ref_def,
            combinTheory.APPLY_UPDATE_THM]
QED

Triviality supervisor_reads:
  arm64_asl_full s ⇒
  (∃pc:word64. NextInstrAddr 64 s = {(Value pc,s)}) ∧
  (∃record. ExceptionSyndrome Exception_SupervisorCall s = {(Value record,s)})
Proof
  strip_tac >>
  `s.regstate.vector_259_bool_reg "FeatureImpl" = features_of asl_profile_v94` by fs full_regs >>
  `(s.regstate.ProcState_reg "PSTATE").ProcState_nRW = 0w` by fs full_regs >>
  rule_assum_tac (PURE_REWRITE_RULE [asl_features_v94_eq]) >>
  conj_tac >>
  aslEvalLib.exec_step_tac (lhs o snd o dest_exists) >>
  aslEvalLib.exec_step_tac (lhs o snd o dest_exists) >>
  aslEvalLib.exec_step_tac (lhs o snd o dest_exists) >>
  aslEvalLib.exec_step_tac (lhs o snd o dest_exists) >>
  simp[]
QED

Triviality svc_route:
  arm64_asl_full a ∧
  (r,z) ∈ AArch64_CallSupervisor imm a ⇒
  ∃target record preferred offset s.
    target ≠ EL0 ∧ arm64_asl_full s ∧
    (r,z) ∈ AArch64_TakeException target record preferred offset s
Proof
  strip_tac >>
  drule_then strip_assume_tac ss_advance_full >>
  rename1 `SSAdvance () a = {(Value (),s)}` >>
  qpat_assum `arm64_asl_full s` (strip_assume_tac o MATCH_MP supervisor_reads) >>
  `(s.regstate.ProcState_reg "PSTATE").ProcState_EL = 0w` by fs full_regs >>
  `EL2Enabled () s = {(Value T,s)}` by simp[full_el2_enabled] >>
  `s.regstate.vector_259_bool_reg "FeatureImpl" = features_of asl_profile_v94` by fs full_regs >>
  `(s.regstate.ProcState_reg "PSTATE").ProcState_nRW = 0w` by fs full_regs >>
  rule_assum_tac (PURE_REWRITE_RULE [asl_features_v94_eq]) >>
  qpat_x_assum `(_,_) ∈ AArch64_CallSupervisor _ _` mp_tac >>
  Cases_on `((27 >< 27) (s.regstate.bitvector_64_reg "HCR_EL2") : word1) = 1w` >>
  svc_exec >> svc_exec >> svc_exec >>
  svc_exec >> svc_exec >> svc_exec >>
  svc_exec >> svc_exec >> svc_exec >>
  svc_exec >> svc_exec >> svc_exec >>
  svc_exec >> svc_exec >> svc_exec >>
  svc_exec >> svc_exec >> svc_exec >>
  svc_exec >> svc_exec >> svc_exec >>
  svc_exec >> svc_exec >> svc_exec >>
  svc_exec >> svc_exec >> svc_exec >>
  svc_exec >> svc_exec >> svc_exec >>
  svc_exec >> svc_exec >> svc_exec >>
  strip_tac >>
  qpat_assum `(_,_) ∈ AArch64_TakeException _ _ _ _ _`
    (fn th =>
      let val args = snd (strip_comb (rand (concl th)))
      in MAP_EVERY EXISTS_TAC args >> simp[armv9_p1Theory.EL0_def] end)
QED

Triviality supervisor_trap_reads:
  arm64_asl_full a ⇒
  (∃pc:word64. ThisInstrAddr 64 a = {(Value pc,a)}) ∧
  (∃record. ExceptionSyndrome Exception_SupervisorCall a = {(Value record,a)})
Proof
  strip_tac >>
  drule_then strip_assume_tac supervisor_reads >>
  `a.regstate.vector_259_bool_reg "FeatureImpl" = features_of asl_profile_v94` by fs full_regs >>
  rule_assum_tac (PURE_REWRITE_RULE [asl_features_v94_eq]) >>
  conj_tac >- (
    aslEvalLib.exec_step_tac (lhs o snd o dest_exists) >>
    aslEvalLib.exec_step_tac (lhs o snd o dest_exists) >>
    simp[]) >>
  metis_tac[]
QED

Triviality svc_trap_route:
  arm64_asl_full a ∧ (r,z) ∈ AArch64_CheckForSVCTrap imm a ⇒
  (r = Value () ∧ z = a) ∨ ∃record preferred offset.
    (r,z) ∈ AArch64_TakeException EL2 record preferred offset a
Proof
  strip_tac >>
  drule_then strip_assume_tac supervisor_trap_reads >>
  `a.regstate.vector_259_bool_reg "FeatureImpl" = features_of asl_profile_v94` by fs full_regs >>
  `(a.regstate.ProcState_reg "PSTATE").ProcState_EL = 0w ∧
   (a.regstate.ProcState_reg "PSTATE").ProcState_nRW = 0w` by fs full_regs >>
  `((34 >< 34) (a.regstate.bitvector_64_reg "HCR_EL2") : word1) = 0w` by
    (fs[arm64_asl_full_def, armv9_typesTheory.HCR_EL2_ref_def] >>
     qpat_x_assum `¬word_bit 34 _` mp_tac >> blastLib.BBLAST_TAC) >>
  `((((34 >< 34) (a.regstate.bitvector_64_reg "HCR_EL2")) : word1) @@
     (((27 >< 27) (a.regstate.bitvector_64_reg "HCR_EL2")) : word1)) ≠ (3w : word2)` by
    (asm_rewrite_tac [] >> blastLib.BBLAST_TAC) >>
  `EL2Enabled () a = {(Value T,a)}` by simp[full_el2_enabled] >>
  `ELUsingAArch32 1w a = {(Value F,a)}` by
    metis_tac[el1_el2_aarch64,armv9_p1Theory.EL1_def] >>
  rule_assum_tac (PURE_REWRITE_RULE [asl_features_v94_eq]) >>
  Cases_on `((52 >< 52) (a.regstate.bitvector_64_reg "HFGITR_EL2") : word1) = 1w` >>
  Cases_on `((27 >< 27) (a.regstate.bitvector_64_reg "SCR_EL3") : word1) = 1w` >>
  qpat_x_assum `(_,_) ∈ AArch64_CheckForSVCTrap _ _` mp_tac >>
  svc_trap_exec >> svc_trap_exec >> svc_trap_exec >>
  svc_trap_exec >> svc_trap_exec >> svc_trap_exec >>
  svc_trap_exec >> svc_trap_exec >> svc_trap_exec >>
  svc_trap_exec >> svc_trap_exec >> svc_trap_exec >>
  svc_trap_exec >> svc_trap_exec >> svc_trap_exec >>
  svc_trap_exec >> svc_trap_exec >> svc_trap_exec >> svc_trap_exec >> svc_trap_exec >> svc_trap_exec >>
  svc_trap_exec >> svc_trap_exec >> svc_trap_exec >>
  svc_trap_exec >> svc_trap_exec >> svc_trap_exec >>
  svc_trap_exec >> svc_trap_exec >> svc_trap_exec >>
  svc_trap_exec >> svc_trap_exec >> svc_trap_exec >>
  svc_trap_exec >> svc_trap_exec >> svc_trap_exec >> svc_trap_exec >> svc_trap_exec >> svc_trap_exec >>
  svc_trap_exec >> svc_trap_exec >> svc_trap_exec >>
  svc_trap_exec >> svc_trap_exec >> svc_trap_exec >>
  svc_trap_exec >> svc_trap_exec >> svc_trap_exec >>
  svc_trap_exec >> svc_trap_exec >> svc_trap_exec >>
  svc_trap_exec >> svc_trap_exec >> svc_trap_exec >>
  rpt strip_tac >> gvs[] >>
  PairCases_on `x'` >> Cases_on `x'0` >>
  gvs[sail2_state_monadTheory.returnS_def]
  >- (disj2_tac >> prove_svc_entry) >>
  prove_svc_entry
QED

Definition branch_exception_rejected_def:
  branch_exception_rejected e z ⇔
    ¬IsSEE e ∧
    (IsExceptionTaken e ⇒
      (PSTATE_ref.read_from z.regstate).ProcState_EL ≠ EL0 ∨
      (Value T,z) ∈ Halted () z ∨ BranchTaken_ref.read_from z.regstate)
End

val check_monad = [branch_outcomes_bind, branch_outcomes_primitives,
  branch_outcomes_if, branch_outcomes_assert, sail2_concurrency_interfaceTheory.bind_def,
  sail2_monadic_combinatorsTheory.and_boolM_def,
  sail2_monadic_combinatorsTheory.or_boolM_def, LET_THM]

Triviality check_feature:
  arm64_asl_full a ⇒ HaveBTIExt () a = {(Value T,a)} ∧
  UsingAArch32 () a = {(Value F,a)} ∧ HaveTME () a = {(Value F,a)}
Proof
  strip_tac >>
  `a.regstate.vector_259_bool_reg "FeatureImpl" = features_of asl_profile_v94` by
    fs[arm64_asl_full_def,armv9_typesTheory.FeatureImpl_ref_def] >>
  `(a.regstate.ProcState_reg "PSTATE").ProcState_nRW = 0w` by
    fs[arm64_asl_full_def,arm64_asl_config_def,armv9_typesTheory.PSTATE_ref_def] >>
  simp[tme_disabled] >>
  rule_assum_tac (PURE_REWRITE_RULE [asl_features_v94_eq]) >>
  conj_tac >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> simp[]
QED

Triviality exists_boolean:
  (∃b. if guard then proposition ⇔ b else ¬b) ∧
  (∃b. if guard then proposition ⇔ b else b)
Proof
  Cases_on `guard` >> simp[]
QED

Triviality check_instruction_reads:
  arm64_asl_full a ⇒
  (∃b. AArch64_ExecutingBROrBLROrRetInstr () a = {(Value b,a)}) ∧
  (∃b. AArch64_ExecutingBTIInstr () a = {(Value b,a)}) ∧
  (∃pc:word64. ThisInstrAddr 64 a = {(Value pc,a)})
Proof
  strip_tac >>
  `a.regstate.vector_259_bool_reg "FeatureImpl" = features_of asl_profile_v94` by
    fs[arm64_asl_full_def,armv9_typesTheory.FeatureImpl_ref_def] >>
  rule_assum_tac (PURE_REWRITE_RULE [asl_features_v94_eq]) >>
  rpt conj_tac >>
  aslEvalLib.exec_step_tac (lhs o snd o dest_exists) >>
  aslEvalLib.exec_step_tac (lhs o snd o dest_exists) >>
  aslEvalLib.exec_step_tac (lhs o snd o dest_exists) >>
  aslEvalLib.exec_step_tac (lhs o snd o dest_exists) >>
  simp[COND_RAND, COND_RATOR, sail2_state_monadTheory.returnS_def,
       exists_boolean]
QED

Triviality full_write_btype_next:
  arm64_asl_full (a with regstate := BTypeNext_ref.write_to v a.regstate) ⇔
  arm64_asl_full a
Proof
  simp (armv9_typesTheory.BTypeNext_ref_def :: aslEvalLib.rel_simps)
QED

Triviality branch_target_check_effect:
  arm64_asl_full a ∧
  (∀va. branch_outcomes (AArch64_BranchTargetException va) a (λu z. F)
                        branch_exception_rejected) ⇒
  branch_outcomes (BranchTargetCheck ()) a (λu z. arm64_asl_full z)
    branch_exception_rejected
Proof
  strip_tac >>
  drule_then strip_assume_tac check_feature >>
  drule_then strip_assume_tac check_instruction_reads >>
  assume_tac (Q.INST [`a` |-> `a`] halted_status) >>
  simp_tac bool_ss (armv9_p3Theory.BranchTargetCheck_def :: check_monad) >>
  simp[branch_outcomes_def, full_write_btype_next,
       sail2_state_monadTheory.returnS_def] >>
  rpt strip_tac >> fs[branch_outcomes_def] >>
  first_assum (fn th =>
    if is_forall (concl th) then
      strip_assume_tac (Q.SPEC `subrange_vec_dec (pc:word64) 51 0 : 52 word` th)
    else NO_TAC) >>
  metis_tac[]
QED


Triviality full_short_circuit_tme:
  arm64_asl_full a ⇒ and_boolM (and_boolM (HaveTME ()) m) n a = {(Value F,a)}
Proof
  strip_tac >> drule_then strip_assume_tac check_feature >>
  simp[sail2_monadic_combinatorsTheory.and_boolM_def,
       sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.bindS_def,
       sail2_state_monadTheory.returnS_def, pred_setTheory.BIGUNION_INSERT,
       pred_setTheory.BIGUNION_EMPTY]
QED

Triviality system_access_check_effect:
  (∀s. arm64_asl_full s ⇒ branch_outcomes (BranchTargetCheck ()) s
             (λu z. arm64_asl_full z) branch_exception_rejected) ∧
  arm64_asl_full a ⇒
  branch_outcomes (AArch64_CheckSystemAccess op0 op1 crn crm op2 rt read) a
    (λu z. arm64_asl_full z) branch_exception_rejected
Proof
  strip_tac >>
  `branch_outcomes (BranchTargetCheck ()) a
     (λu z. arm64_asl_full z) branch_exception_rejected` by metis_tac[] >>
  drule_then strip_assume_tac check_feature >>
  simp_tac bool_ss
    [armv9_p4Theory.AArch64_CheckSystemAccess_def, sail2_concurrency_interfaceTheory.bind_def,
     branch_outcomes_bind, branch_outcomes_if, branch_outcomes_primitives] >>
  simp[branch_outcomes_def, full_short_circuit_tme, sail2_state_monadTheory.returnS_def] >>
  fs[branch_outcomes_def] >>
  rpt strip_tac >>
  `arm64_asl_full z'` by metis_tac[] >>
  fs[full_short_circuit_tme]
QED

Theorem msr_immediate_see:
  op2 = 0w ∨ op2 = 1w ∨ op2 = 2w ⇒
  decode_msr_imm_aarch64_instrs_system_register_cpsr op2 crm 0w a =
    {(Ex (Throw (Error_See
      (if op2 = 0w then "CFINV" else if op2 = 1w then "XAFLAG" else "AXFLAG"))),a)}
Proof
  strip_tac >> gvs[] >>
  aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >>
  simp[]
QED

Triviality check_msr_features:
  arm64_asl_full a ⇒ HaveSME () a = {(Value F,a)} ∧
  HaveMTEExt () a = {(Value F,a)} ∧ HaveVirtHostExt () a = {(Value T,a)}
Proof
  strip_tac >>
  `a.regstate.vector_259_bool_reg "FeatureImpl" = features_of asl_profile_v94` by
    fs[arm64_asl_full_def,armv9_typesTheory.FeatureImpl_ref_def] >>
  rule_assum_tac (PURE_REWRITE_RULE [asl_features_v94_eq]) >>
  rpt conj_tac >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> simp[]
QED

Triviality branch_cont_full:
  branch_outcomes m a (λu z. arm64_asl_full z) thrown ∧
  (∀u z. arm64_asl_full z ⇒ normal u z) ⇒
  branch_outcomes m a normal thrown
Proof
  simp[branch_outcomes_def] >> metis_tac[]
QED

val msr_eval_simps =
  branch_exception_rejected_def :: check_monad @
  [pairTheory.UNCURRY, branch_outcomes_primitives, sail2_operators_mwordsTheory.concat_vec_def,
   sail2_operators_mwordsTheory.subrange_vec_dec_def, sail2_valuesTheory.nat_of_int_def,
   armv9_p1Theory.EL0_def, armv9_p1Theory.EL1_def, armv9_p1Theory.EL2_def,
   armv9_p1Theory.EL3_def, armv9_p1Theory.IsSEE_def, armv9_p1Theory.IsExceptionTaken_def,
   undefined_overrideTheory.undefined_bitvector0_def, undefined_overrideTheory.internal_pick1_def,
   armv9_p1Theory.undefined_PSTATEField_def, lemTheory.w2ui_def]

Triviality reject_msr_immediate:
  (∀s. arm64_asl_full s ⇒
       branch_outcomes (AArch64_CheckSystemAccess 0w op1 4w crm op2 31w 0w) s
         (λu z. arm64_asl_full z) branch_exception_rejected) ∧
  arm64_asl_full a ∧
  ¬(op1 = 0w ∧ (op2 = 0w ∨ op2 = 1w ∨ op2 = 2w)) ∧
  ¬(op1 = 3w ∧ (op2 = 1w ∨ op2 = 2w ∨ op2 = 6w ∨ op2 = 7w)) ⇒
  branch_outcomes (decode_msr_imm_aarch64_instrs_system_register_cpsr op2 crm op1) a
    (λu z. F) branch_exception_rejected
Proof
  strip_tac >>
  `¬(op1 = 0w ∧ op2 = 0w) ∧ ¬(op1 = 0w ∧ op2 = 1w) ∧
     ¬(op1 = 0w ∧ op2 = 2w)` by metis_tac[] >>
  asm_simp_tac bool_ss
    (armv9_p30Theory.decode_msr_imm_aarch64_instrs_system_register_cpsr_def ::
     check_monad) >>
  irule branch_cont_full >> reverse conj_tac
  >- metis_tac[] >>
  rpt strip_tac >> BETA_TAC >>
  rename1 `arm64_asl_full post` >>
  `(PSTATE_ref.read_from post.regstate).ProcState_EL = 0w` by
    fs[arm64_asl_full_def,arm64_asl_config_def,armv9_typesTheory.PSTATE_ref_def] >>
  qpat_assum `arm64_asl_full post` (strip_assume_tac o MATCH_MP check_msr_features) >>
  qpat_x_assum `∀s. arm64_asl_full s ⇒ _` kall_tac >>
  Cases_on `op1 = 3w`
  >- (
    `op2 = 0w ∨ op2 = 3w ∨ op2 = 4w ∨ op2 = 5w` by
      (qpat_assum `¬(op1 = 3w ∧ _)` mp_tac >>
       qpat_assum `op1 = 3w` (fn th => PURE_REWRITE_TAC [th]) >>
       blastLib.BBLAST_TAC) >>
    gvs[] >>
    simp_tac (srw_ss() ++ intSimps.INT_REDUCE_ss ++ wordsLib.WORD_GROUND_ss)
      msr_eval_simps >>
    gvs[branch_outcomes_def, sail2_state_monadTheory.returnS_def]) >>
  `op1 = 0w ∨ op1 = 1w ∨ op1 = 2w ∨ op1 = 3w ∨
   op1 = 4w ∨ op1 = 5w ∨ op1 = 6w ∨ op1 = 7w` by blastLib.BBLAST_TAC >>
  gvs[] >>
  simp_tac (srw_ss() ++ intSimps.INT_REDUCE_ss ++ wordsLib.WORD_GROUND_ss)
    msr_eval_simps >>
  gvs[branch_outcomes_def, sail2_state_monadTheory.returnS_def]
QED

Triviality slice_crn:
  (slice (crn:word4) 0 4 : word4) = crn
Proof
  simp[sail2_operators_mwordsTheory.slice_def,
       sail2_operators_mwordsTheory.subrange_vec_dec_def,
       sail2_valuesTheory.nat_of_int_def, integerTheory.INT_ABS_NUM] >>
  blastLib.BBLAST_TAC
QED

Triviality show_word_slice_1w:
  (slice (1w:word2) 0 2 : word2) = 1w
Proof
  EVAL_TAC
QED

val sysl_exec = branch_exec_with (aslEvalLib.exec_cmp_with [``AArch64_SystemAccessTrap``] I) 4
val sysl_outcomes = [
  sail2_concurrency_interfaceTheory.bind_def,
  sail2_concurrency_interfaceTheory.liftR_def,
  sail2_state_monadTheory.liftRS_def, sail2_state_monadTheory.try_catchS_def,
  sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def,
  sail2_state_monadTheory.throwS_def, pred_setTheory.IN_BIGUNION_IMAGE,
  pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY,
  armv9_p1Theory.IsSEE_def, armv9_p1Theory.IsExceptionTaken_def, slice_crn]

Triviality unallocated_sysl_paths:
  arm64_asl_full a ∧
  (r,z) ∈ AArch64_UnallocatedSysRegAccess 1w op1 crn op2 crm F t a ⇒
  (∃e. r = Ex (Throw e) ∧ ¬IsSEE e ∧ ¬IsExceptionTaken e) ∨
  (r,z) ∈ AArch64_SystemAccessTrap EL2 24 a
Proof
  strip_tac >>
  `(a.regstate.ProcState_reg "PSTATE").ProcState_EL = 0w` by
    fs[arm64_asl_full_def,arm64_asl_config_def,armv9_typesTheory.PSTATE_ref_def] >>
  qpat_x_assum `(_,_) ∈ AArch64_UnallocatedSysRegAccess _ _ _ _ _ _ _ _` mp_tac >>
  Cases_on `crn = 11w ∨ crn = 15w` >>
  Cases_on `((20 >< 20) (a.regstate.bitvector_64_reg "HCR_EL2") : word1) = 1w` >>
  sysl_exec >> sysl_exec >> sysl_exec >> sysl_exec >> sysl_exec >> sysl_exec >>
  sysl_exec >> sysl_exec >> sysl_exec >> sysl_exec >> sysl_exec >> sysl_exec >>
  asm_simp_tac (srw_ss()) sysl_outcomes >>
  rpt strip_tac >>
  gvs (show_word_slice_1w :: sysl_outcomes) >>
  rename1 `out ∈ AArch64_SystemAccessTrap 2w 24 a` >>
  PairCases_on `out` >> Cases_on `out0` >>
  gvs (armv9_p1Theory.EL2_def :: sysl_outcomes) >>
  Cases_on `e`  >>
  gvs (armv9_p1Theory.EL2_def :: sysl_outcomes)
QED

val sysl_subranges = map (fn n =>
  INST_TYPE [alpha |-> fcpSyntax.mk_int_numeric_type n] integer_subrange_word
  |> SIMP_RULE (bool_ss ++ wordsLib.SIZES_ss ++ intReduce.INT_REDUCE_ss) []) [2,3,4]

Triviality sysl_unallocated_call:
  ¬(op1 = 3w ∧ crn = 7w ∧ crm = 7w ∧ (op2 = 1w ∨ op2 = 3w)) ⇒
  decode_sysl_aarch64_instrs_system_sysops rt op2 crm crn op1 1w =
    bindS (AArch64_CheckSystemAccess 1w op1 crn crm op2 rt 1w)
      (λu. AArch64_UnallocatedSysRegAccess 1w op1 crn op2 crm F (w2ui rt))
Proof
  strip_tac >>
  `¬(crm = 7w ∧ crn = 7w ∧ op1 = 3w ∧ op2 = 3w) ∧
   ¬(crm = 7w ∧ crn = 7w ∧ op1 = 3w ∧ op2 = 1w)` by metis_tac[] >>
  asm_simp_tac bool_ss
    ([armv9_p31Theory.decode_sysl_aarch64_instrs_system_sysops_def,
      armv9_p31Theory.execute_aarch64_instrs_system_sysops_def, LET_THM,
      armv9_p25Theory.AArch64_SysInstrWithResult_def,
      sail2_concurrency_interfaceTheory.bind_def, armv9_p19Theory.AArch64_AutoGen_SysInstrWithResult_def,
      lemTheory.w2ui_def, integer_wordTheory.i2w_pos, wordsTheory.n2w_w2n] @ sysl_subranges) >>
  irule (METIS_PROVE [] ``(∀u. f u = g u) ⇒ bindS m f = bindS m g``) >>
  Cases >>
  simp[FUN_EQ_THM, sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.read_regS_def,
       sail2_state_monadTheory.readS_def, sail2_state_monadTheory.returnS_def,
       pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY,
       GSYM CONJ_ASSOC]
QED

Triviality reject_entry:
  arm64_asl_full a ∧ target ≠ EL0 ⇒
  branch_outcomes (AArch64_TakeException target record preferred offset) a
    (λu z. F) branch_exception_rejected
Proof
  strip_tac >>
  drule_all_then (strip_assume_tac o REWRITE_RULE [branch_outcomes_def]) take_exception_effect >>
  simp[branch_outcomes_def, branch_exception_rejected_def] >>
  metis_tac[]
QED

Triviality reject_bti_exception:
  arm64_asl_full a ⇒
  branch_outcomes (AArch64_BranchTargetException va) a (λu z. F)
    branch_exception_rejected
Proof
  simp[branch_outcomes_def] >>
  rpt strip_tac >> drule_all_then strip_assume_tac branch_target_entry >>
  drule_all_then (strip_assume_tac o REWRITE_RULE [branch_outcomes_def]) reject_entry >>
  metis_tac[]
QED

Triviality check_system_access:
  arm64_asl_full a ⇒
  branch_outcomes (AArch64_CheckSystemAccess op0 op1 crn crm op2 rt rd) a
    (λu z. arm64_asl_full z) branch_exception_rejected
Proof
  strip_tac >> irule system_access_check_effect >>
  rw[] >> irule branch_target_check_effect >> simp[reject_bti_exception]
QED

Triviality reject_system_trap:
  arm64_asl_full a ⇒
  branch_outcomes (AArch64_SystemAccessTrap EL2 24) a
    (λu z. F) branch_exception_rejected
Proof
  simp[branch_outcomes_def] >>
  rpt strip_tac >> drule_all_then strip_assume_tac system_trap_entry >>
  drule_all_then (strip_assume_tac o REWRITE_RULE [branch_outcomes_def]) reject_entry >>
  metis_tac[]
QED

Theorem reject_sysl:
  arm64_asl_full a ∧
  ¬(op1 = 3w ∧ crn = 7w ∧ crm = 7w ∧ (op2 = 1w ∨ op2 = 3w)) ⇒
  branch_outcomes (decode_sysl_aarch64_instrs_system_sysops rt op2 crm crn op1 1w) a
    (λu z. F) branch_exception_rejected
Proof
  strip_tac >>
  drule_then (fn th => PURE_REWRITE_TAC [th]) sysl_unallocated_call >>
  pure_once_rewrite_tac[branch_outcomes_bind] >>
  irule branch_cont_full >> reverse conj_tac >- simp[check_system_access] >>
  simp[branch_outcomes_def] >>
  rpt strip_tac >>
  drule_all_then strip_assume_tac unallocated_sysl_paths >>
  gvs[branch_exception_rejected_def] >>
  metis_tac[REWRITE_RULE [branch_outcomes_def,branch_exception_rejected_def] reject_system_trap]
QED

Triviality reject_svc_entry:
  arm64_asl_full a ⇒
  branch_outcomes (AArch64_CallSupervisor imm) a
    (λu z. F) branch_exception_rejected
Proof
  simp[branch_outcomes_def] >>
  rpt strip_tac >> drule_all_then strip_assume_tac svc_route >>
  drule_all_then (strip_assume_tac o REWRITE_RULE [branch_outcomes_def]) reject_entry >>
  metis_tac[]
QED

Triviality svc_trap_effect:
  arm64_asl_full a ⇒
  branch_outcomes (AArch64_CheckForSVCTrap imm) a
    (λu z. arm64_asl_full z) branch_exception_rejected
Proof
  simp[branch_outcomes_def] >>
  rpt strip_tac >>
  drule_all_then strip_assume_tac svc_trap_route >>
  gvs[] >>
  `EL2 ≠ EL0` by EVAL_TAC >>
  drule_all_then (strip_assume_tac o REWRITE_RULE [branch_outcomes_def]) reject_entry >>
  metis_tac[]
QED

Theorem reject_svc:
  arm64_asl_full a ⇒
  branch_outcomes (decode_svc_aarch64_instrs_system_exceptions_runtime_svc imm) a
    (λu z. F) branch_exception_rejected
Proof
  strip_tac >>
  simp_tac bool_ss
    [armv9_p31Theory.decode_svc_aarch64_instrs_system_exceptions_runtime_svc_def,
     armv9_p31Theory.execute_aarch64_instrs_system_exceptions_runtime_svc_def,
     sail2_concurrency_interfaceTheory.bind_def, LET_THM, branch_outcomes_bind] >>
  irule branch_cont_full >> simp[reject_svc_entry, svc_trap_effect]
QED

Triviality breakpoint_effect:
  arm64_asl_full a ⇒
  branch_outcomes (AArch64_SoftwareBreakpoint imm) a (λu z. F)
    branch_exception_rejected
Proof
  simp[branch_outcomes_def] >>
  rpt strip_tac >> drule_all_then strip_assume_tac breakpoint_entry >>
  drule_all_then (strip_assume_tac o REWRITE_RULE [branch_outcomes_def]) reject_entry >>
  metis_tac[]
QED

Theorem reject_brk:
  arm64_asl_full a ⇒
  branch_outcomes (decode_brk_aarch64_instrs_system_exceptions_debug_breakpoint imm) a
    (λu z. F) branch_exception_rejected
Proof
  strip_tac >>
  simp_tac bool_ss
    [armv9_p25Theory.decode_brk_aarch64_instrs_system_exceptions_debug_breakpoint_def,
     armv9_p25Theory.execute_aarch64_instrs_system_exceptions_debug_breakpoint_def,
     LET_THM, sail2_concurrency_interfaceTheory.bind_def] >>
  irule branch_read_cont >>
  reverse conj_tac
  >- (drule_then strip_assume_tac check_feature >> simp[branch_outcomes_def]) >>
  Cases >>
  simp[armv9_p4Theory.SetBTypeCompatible_def, branch_outcomes_bind,
       branch_outcomes_primitives] >>
  irule breakpoint_effect >>
  fs (armv9_typesTheory.BTypeCompatible_ref_def :: aslEvalLib.rel_simps)
QED

Theorem reject_msr_immediate_fields:
  arm64_asl_full a ∧
  ¬(op1 = 0w ∧ (op2 = 0w ∨ op2 = 1w ∨ op2 = 2w)) ∧
  ¬(op1 = 3w ∧ (op2 = 1w ∨ op2 = 2w ∨ op2 = 6w ∨ op2 = 7w)) ⇒
  branch_outcomes (decode_msr_imm_aarch64_instrs_system_register_cpsr op2 crm op1) a
    (λu z. F) branch_exception_rejected
Proof
  strip_tac >> irule reject_msr_immediate >> fs[check_system_access]
QED

Triviality halt_permitted_is_read:
  arm64_asl_full a ⇒ ∃allowed. HaltingAllowed () a = {(Value allowed,a)}
Proof
  strip_tac >>
  `a.regstate.vector_259_bool_reg "FeatureImpl" = features_of asl_profile_v94` by
    fs[arm64_asl_full_def, armv9_typesTheory.FeatureImpl_ref_def] >>
  `(a.regstate.ProcState_reg "PSTATE").ProcState_EL = 0w` by
    fs[arm64_asl_full_def, arm64_asl_config_def, armv9_typesTheory.PSTATE_ref_def] >>
  `(5 >< 0) (a.regstate.bitvector_32_reg "_EDSCR") = (2w:word6)` by
    fs[arm64_asl_full_def, arm64_asl_config_def, armv9_typesTheory.EDSCR_ref_def] >>
  rule_assum_tac (PURE_REWRITE_RULE [asl_features_v94_eq]) >>
  aslEvalLib.EXEC_AT_TAC ``HaltingAllowed () a`` [] >>
  simp[]
QED


Triviality halt_update_then_end:
  a.regstate.vector_259_bool_reg "FeatureImpl" = features_of asl_profile_v94 ∧
  (a.regstate.ProcState_reg "PSTATE").ProcState_EL = 0w ∧
  (a.regstate.ProcState_reg "PSTATE").ProcState_nRW = 0w ∧
  ((0 >< 0) (a.regstate.bitvector_64_reg "SCR_EL3") : word1) = 1w ∧
  get_EDSCR_Type_STATUS (EDSCR_ref.read_from a.regstate) = DebugHalt_HaltInstruction ⇒
  ∀r z.
    (r,z) ∈ bindS (UpdateEDSCRFields ()) (λu. EndOfInstruction ()) a ⇒
    r = Ex (Throw (Error_ExceptionTaken ())) ∧ (Value T,z) ∈ Halted () z
Proof
  strip_tac >>
  simp[sail2_state_monadTheory.bindS_def, pred_setTheory.IN_BIGUNION_IMAGE] >>
  rpt strip_tac >>
  PairCases_on `x` >>
  drule_all_then strip_assume_tac update_edscr_keeps_halted >>
  gvs[armv9_p1Theory.EndOfInstruction_def, sail2_state_monadTheory.throwS_def] >>
  simp[halted_after_status]
QED

val halt_tail = PURE_ONCE_REWRITE_RULE [sail2_state_monadTheory.bindS_def] halt_update_then_end

val halt_exec = branch_exec_with (aslEvalLib.exec_cmp_with [``UpdateEDSCRFields``] I) 4

Triviality halt_low_bits:
  ((5 >< 0) (word_modify (λi. COND (29 ≤ i ∧ i ≤ 30) ((x:word2) ' (i − 29))) (d:word32)) : word6) =
    ((5 >< 0) d : word6) ∧
  ((5 >< 0) (word_modify (λi. COND (0 ≤ i ∧ i ≤ 5) ((47w:word6) ' (i − 0)))
     (d:word32)) : word6) = 47w
Proof
  simp[wordsTheory.word_modify_def] >> blastLib.BBLAST_TAC
QED

fun normalize_halt_registers (asms,g) =
  let
    val eqs = find_terms
      (fn t => is_eq t andalso type_of (lhs t) = ``:string`` andalso
               null (free_vars t)) g
  in PURE_REWRITE_TAC (COND_CLAUSES :: map EVAL eqs) (asms,g) end

Triviality halt_instruction_sets_halted:
  arm64_asl_full a ∧ (r,z) ∈ Halt__1 DebugHalt_HaltInstruction F a ⇒
  r = Ex (Throw (Error_ExceptionTaken ())) ∧ (Value T, z) ∈ Halted () z
Proof
  strip_tac >>
  `a.regstate.vector_259_bool_reg "FeatureImpl" = features_of asl_profile_v94` by
    fs[arm64_asl_full_def, armv9_typesTheory.FeatureImpl_ref_def] >>
  `(a.regstate.ProcState_reg "PSTATE").ProcState_EL = 0w ∧
   (a.regstate.ProcState_reg "PSTATE").ProcState_nRW = 0w` by
    fs[arm64_asl_full_def, arm64_asl_config_def, armv9_typesTheory.PSTATE_ref_def] >>
  `(0 >< 0) (a.regstate.bitvector_64_reg "SCR_EL3") = (1w:word1)` by
    (fs[arm64_asl_full_def, arm64_asl_config_def, armv9_typesTheory.SCR_EL3_ref_def] >>
     qpat_x_assum `word_bit 0 _` mp_tac >> blastLib.BBLAST_TAC) >>
  rule_assum_tac (PURE_REWRITE_RULE [asl_features_v94_eq]) >>
  Cases_on `a.regstate.Signal_reg "DBGEN"` >>
  Cases_on `a.regstate.Signal_reg "SPIDEN"` >>
  qpat_x_assum `(_,_) ∈ Halt__1 _ _ _` mp_tac >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  halt_exec >> halt_exec >> halt_exec >>
  qmatch_goalsub_abbrev_tac `UpdateEDSCRFields () post` >>
  simp_tac bool_ss [] >>
  disch_tac >>
  SUBGOAL_THEN ``post.regstate.vector_259_bool_reg "FeatureImpl" = features_of asl_profile_v94 ∧
                 (post.regstate.ProcState_reg "PSTATE").ProcState_EL = 0w ∧
                 (post.regstate.ProcState_reg "PSTATE").ProcState_nRW = 0w ∧
                 ((0 >< 0) (post.regstate.bitvector_64_reg "SCR_EL3") : word1) = 1w ∧
                 get_EDSCR_Type_STATUS (EDSCR_ref.read_from post.regstate) = DebugHalt_HaltInstruction``
    (fn th => match_mp_tac (Q.SPECL [`r`,`z`] (MATCH_MP halt_tail th)) >> asm_rewrite_tac []) >>
  rpt conj_tac >>
  qpat_x_assum `(_,_) ∈ _` kall_tac >>
  qpat_x_assum `Abbrev (post = _)`
    (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
  PURE_REWRITE_TAC [armv9_typesTheory.regstate_accfupds,
      sail2_state_monadTheory.sequential_state_accfupds,
      armv9_typesTheory.ProcState_accfupds, combinTheory.APPLY_UPDATE_THM,
      sail2_valuesTheory.register_ref_accessors, armv9_typesTheory.EDSCR_Type_accessors,
      combinTheory.K_THM, BETA_THM,
      armv9_typesTheory.EDSCR_ref_def, armv9_p1Theory.get_EDSCR_Type_STATUS_def,
      armv9_p1Theory.DebugHalt_HaltInstruction_def,
      sail2_operators_mwordsTheory.subrange_vec_dec_def, sail2_valuesTheory.nat_of_int_def,
      asl_features_v94_eq] >>
  asm_rewrite_tac [] >>
  PURE_REWRITE_TAC [armv9_typesTheory.ProcState_accfupds] >>
  asm_rewrite_tac [] >>
  normalize_halt_registers >>
  normalize_halt_registers >>
  normalize_halt_registers >>
  asm_rewrite_tac [] >>
  PURE_REWRITE_TAC [sail2_valuesTheory.register_ref_accfupds,
      armv9_typesTheory.EDSCR_Type_accfupds, armv9_typesTheory.EDSCR_Type_accessors,
      combinTheory.K_THM, combinTheory.I_THM, BETA_THM,
      armv9_typesTheory.regstate_accfupds, combinTheory.APPLY_UPDATE_THM] >>
  normalize_halt_registers >>
  normalize_halt_registers >>
  PURE_REWRITE_TAC [EVAL ``Num (5:int)``, EVAL ``Num (0:int)``] >>
  aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >>
  simp[halt_low_bits] >>
  blastLib.BBLAST_TAC
QED
Triviality edscr_read_value:
  ∃d. EDSCR_read () a = {(Value d,a)}
Proof
  aslEvalLib.exec_step_tac (lhs o snd o dest_exists) >>
  aslEvalLib.exec_step_tac (lhs o snd o dest_exists) >>
  simp[]
QED

val hlt_exec = branch_exec_with
  (aslEvalLib.exec_cmp_with [``Halt__1``, ``HaltingAllowed``, ``EDSCR_read``] I) 4

Triviality reject_hlt:
  arm64_asl_full a ∧
  (r, z) ∈ decode_hlt_aarch64_instrs_system_exceptions_debug_halt imm a ⇒
  (r = Value () ∨ ∃e. r = Ex (Throw e) ∧ (IsSEE e ∨ IsExceptionTaken e)) ⇒
  r = Ex (Throw (Error_ExceptionTaken ())) ∧ (Value T, z) ∈ Halted () z
Proof
  strip_tac >> DISCH_TAC >>
  drule_then strip_assume_tac halt_permitted_is_read >>
  rename1 `HaltingAllowed () a = {(Value permit,a)}` >>
  strip_assume_tac (Q.INST [`a` |-> `a`] edscr_read_value) >>
  rename1 `EDSCR_read () a = {(Value d,a)}` >>
  `a.regstate.vector_259_bool_reg "FeatureImpl" = features_of asl_profile_v94` by
    fs[arm64_asl_full_def,armv9_typesTheory.FeatureImpl_ref_def] >>
  rule_assum_tac (PURE_REWRITE_RULE [asl_features_v94_eq]) >>
  Cases_on `((14 >< 14) d.EDSCR_Type_bits : word1) = 0w` >>
  Cases_on `permit` >>
  qpat_x_assum `(_,_) ∈ decode_hlt_aarch64_instrs_system_exceptions_debug_halt _ _` mp_tac >>
  hlt_exec >> hlt_exec >> hlt_exec >>
  hlt_exec >> hlt_exec >> hlt_exec >>
  hlt_exec >> hlt_exec >>
  simp[armv9_p1Theory.DebugHalt_HaltInstruction_def] >>
  strip_tac
  >- gvs[armv9_p1Theory.IsSEE_def,
          armv9_p1Theory.IsExceptionTaken_def]
  >- gvs[armv9_p1Theory.IsSEE_def,
          armv9_p1Theory.IsExceptionTaken_def]
  >- (qmatch_asmsub_abbrev_tac `Halt__1 47w F post` >>
      `arm64_asl_full post` by fs (Abbr`post` :: aslEvalLib.rel_simps) >>
      drule_all_then ACCEPT_TAC
        (REWRITE_RULE [armv9_p1Theory.DebugHalt_HaltInstruction_def]
           halt_instruction_sets_halted)) >>
  gvs[armv9_p1Theory.IsSEE_def,
      armv9_p1Theory.IsExceptionTaken_def]
QED

Theorem reject_hlt_outcomes:
  arm64_asl_full a ⇒
  branch_outcomes (decode_hlt_aarch64_instrs_system_exceptions_debug_halt imm) a
    (λu z. F) branch_exception_rejected
Proof
  simp[branch_outcomes_def, branch_exception_rejected_def] >>
  strip_tac >> conj_tac
  >- (rpt strip_tac >> rename1 `(Value (),z) ∈ _` >>
      mp_tac (Q.INST [`r` |-> `Value ()`, `z` |-> `z`] reject_hlt) >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  rename1 `(Ex (Throw e),z) ∈ _` >>
  Cases_on `IsSEE e ∨ IsExceptionTaken e`
  >- (mp_tac (Q.INST [`r` |-> `Ex (Throw e)`, `z` |-> `z`] reject_hlt) >>
      simp[] >> strip_tac >> gvs[armv9_p1Theory.IsSEE_def]) >>
  fs[]
QED
