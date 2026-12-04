Theory aslCompleteBranchNonVacuity
Ancestors aslLemmas aslStep aslNonVacuity aslDecodeNonVacuity arm64Isa
Libs aslEvalLib wordsLib

Definition set_branch_witness_registers_def:
  set_branch_witness_registers w hcr scr sctlr a =
    a with regstate updated_by
      (λrs. rs with <|
         bitvector_64_reg := rs.bitvector_64_reg
           ⦇"SCTLR_EL1" ↦ sctlr; "HCR_EL2" ↦ hcr; "SCR_EL3" ↦ scr;
             "TCR_EL1" ↦ 0x100010w; "MDCCSR_EL0" ↦ 0w; "MDCR_EL2" ↦ 1w;
             "HFGITR_EL2" ↦ 0w⦈;
         bitvector_32_reg := rs.bitvector_32_reg
           ⦇"__ThisInstr" ↦ w; "_EDSCR" ↦ 2w; "MDCR_EL3" ↦ 0w⦈;
         bitvector_1_reg := rs.bitvector_1_reg⦇"EventRegister" ↦ 1w⦈;
         int_reg := rs.int_reg⦇"SEE" ↦ -1; "NUM_PMU_COUNTERS" ↦ 1⦈;
         ProcState_reg := rs.ProcState_reg
           ⦇"PSTATE" ↦ (rs.ProcState_reg "PSTATE" with ProcState_A := 0w)⦈
       |>)
End

Definition branch_witness_def:
  branch_witness w =
    set_branch_witness_registers w
      (if MEM w [0x54000010w; 0xd61f081fw; 0xd63f081fw; 0xd65f0bffw;
                 0xd503219fw; 0xd50321dfw; 0xd503211fw; 0xd503215fw; 0xd50320ffw]
       then 0x80000000w else 0w)
      (if MEM w [0xd52b7720w; 0xd52b7760w; 0xd53b4200w;
                 0xd51b4200w; 0xd503415fw; 0xd50b7380w] then 1w else 0x401w)
      (if w = 0xd50b7380w then 0x400w else 0x4054400w)
      (asl_witness (features_of asl_profile_v94)
        ((decode_witness w) with regs := (λr. if r = 0w then 0x1000000w else 0w)))
End

Triviality full_set_witness_registers:
  arm64_asl_config a ∧
  FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94 ∧
  ¬word_bit 34 hcr ∧ word_bit 0 scr ∧ ¬word_bit 1 sctlr ∧ ¬word_bit 24 sctlr ⇒
  arm64_asl_full (set_branch_witness_registers w hcr scr sctlr a)
Proof
  simp_tac (srw_ss()) (set_branch_witness_registers_def :: aslEvalLib.rel_simps) >>
  simp[LET_THM, EVAL ``word_bit 37 (0x100010w:word64)``,
                EVAL ``word_bit 38 (0x100010w:word64)``]
QED

Triviality branch_witness_full:
  arm64_asl_full (branch_witness w)
Proof
  rewrite_tac[branch_witness_def] >> irule full_set_witness_registers >>
  simp[asl_witness_config, COND_RAND, COND_RATOR] >> EVAL_TAC
QED

Triviality branch_witness_registers:
  SEE_ref.read_from (branch_witness w).regstate = -1 ∧
  ¬BranchTaken_ref.read_from (branch_witness w).regstate ∧
  ¬(branch_witness w).regstate.bool_reg "InGuardedPage" ∧
  (branch_witness w).regstate.bitvector_32_reg "__ThisInstr" = w ∧
  (branch_witness w).regstate.bitvector_1_reg "EventRegister" = 1w ∧
  (branch_witness w).regstate.bitvector_64_reg "SCTLR_EL1" =
    (if w = 0xd50b7380w then 0x400w else 0x4054400w) ∧
  (branch_witness w).regstate.bitvector_64_reg "HCR_EL2" =
    (if MEM w [0x54000010w; 0xd61f081fw; 0xd63f081fw; 0xd65f0bffw;
               0xd503219fw; 0xd50321dfw; 0xd503211fw; 0xd503215fw; 0xd50320ffw]
     then 0x80000000w else 0w) ∧
  (branch_witness w).regstate.bitvector_64_reg "SCR_EL3" =
    (if MEM w [0xd52b7720w; 0xd52b7760w; 0xd53b4200w;
               0xd51b4200w; 0xd503415fw; 0xd50b7380w] then 1w else 0x401w) ∧
  (branch_witness w).regstate.bitvector_64_reg "TCR_EL1" = 0x100010w ∧
  (branch_witness w).regstate.bitvector_64_reg "HFGITR_EL2" = 0w ∧
  (branch_witness w).regstate.bitvector_64_reg "MDCR_EL2" = 1w ∧
  (branch_witness w).regstate.bitvector_32_reg "MDCR_EL3" = 0w ∧
  (branch_witness w).regstate.bitvector_32_reg "_EDSCR" = 2w ∧
  (branch_witness w).regstate.bitvector_64_reg "MDCCSR_EL0" = 0w ∧
  (branch_witness w).regstate.int_reg "NUM_PMU_COUNTERS" = 1 ∧
  ((branch_witness w).regstate.ProcState_reg "PSTATE").ProcState_Z = 0w ∧
  ((branch_witness w).regstate.ProcState_reg "PSTATE").ProcState_A = 0w ∧
  (branch_witness w).regstate.bitvector_64_reg "R0" = 0x1000000w ∧
  (branch_witness w).regstate.bitvector_64_reg "R30" = 0w
Proof
  PURE_REWRITE_TAC [branch_witness_def, set_branch_witness_registers_def,
    asl_witness_def, armv9_typesTheory.SEE_ref_def, armv9_typesTheory.BranchTaken_ref_def] >>
  PURE_REWRITE_TAC [sail2_valuesTheory.register_ref_accfupds,
    sail2_state_monadTheory.sequential_state_accfupds,
    sail2_state_monadTheory.sequential_state_accessors] >>
  BETA_TAC >>
  PURE_REWRITE_TAC [armv9_typesTheory.regstate_accfupds,
    armv9_typesTheory.regstate_accessors, combinTheory.APPLY_UPDATE_THM, combinTheory.K_THM] >>
  CONV_TAC (DEPTH_CONV stringLib.string_EQ_CONV) >>
  PURE_REWRITE_TAC [COND_CLAUSES, armv9_typesTheory.ProcState_accfupds] >>
  PURE_REWRITE_TAC [decode_witness_def, witness_pstate_def, witness_x64_def] >>
  simp[bitstringTheory.v2w_F]
QED

Triviality branch_witness_related:
  state_rel ((decode_witness w) with regs := (λr. if r = 0w then 0x1000000w else 0w))
    (branch_witness w) ∧
  fetch functional_storage ((decode_witness w) with regs := (λr. if r = 0w then 0x1000000w else 0w)) = w ∧
  (decode_witness w).pc && 3w = 0w ∧
  access_ok functional_storage Execute 4 (decode_witness w) (decode_witness w).pc
Proof
  conj_tac
  >- (rewrite_tac[branch_witness_def, set_branch_witness_registers_def] >>
      qmatch_goalsub_abbrev_tac `asl_witness fs s` >>
      assume_tac (CONJUNCT1 (Q.INST [`f` |-> `fs`, `s` |-> `s`] asl_witness_config)) >>
      fs[state_rel_def, gpr_rel_def, vreg_rel_def, flag_rel_def,
         armv9_typesTheory.PC_ref_def, armv9_typesTheory.SP_EL0_ref_def,
         armv9_typesTheory.PSTATE_ref_def, armv9_typesTheory.Z_ref_def,
         combinTheory.APPLY_UPDATE_THM]) >>
  conj_tac >- (EVAL_TAC >> blastLib.BBLAST_TAC) >>
  EVAL_TAC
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

Triviality branch_witness_step:
  (Value (),z) ∈ asl_execute w (branch_witness w) ⇒
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  strip_tac >>
  qabbrev_tac `s = (decode_witness w) with regs := (λ(r:word5). if r=0w then (0x1000000w:word64) else 0w)` >>
  qexists_tac `s` >> qexists_tac `branch_witness w` >>
  (MAP_EVERY assume_tac o CONJUNCTS) (Q.INST [`w` |-> `w`] branch_witness_related) >>
  assume_tac (Q.INST [`w` |-> `w`] branch_witness_registers) >>
  `state_rel s (branch_witness w) ∧ fetch functional_storage s = w` by
    (unabbrev_all_tac >> asm_rewrite_tac[] >> EVAL_TAC >> blastLib.BBLAST_TAC) >>
  `arm64_asl_full (branch_witness w)` by simp[branch_witness_full] >>
  `s.pc && 3w = 0w ∧ access_ok functional_storage Execute 4 s s.pc` by
    (unabbrev_all_tac >> fs[] >> EVAL_TAC) >>
  asm_simp_tac bool_ss [] >>
  SUBGOAL_THEN ``state_rel s (branch_witness w) ∧
                  (arm64_asl_ok (branch_witness w) ∨ arm64_asl_full (branch_witness w)) ∧
                  s.pc && 3w = 0w``
    (SUBST1_TAC o MATCH_MP asl_next_fetch_profiles) >- fs[] >>
  `(branch_witness w).regstate.bool_reg "__BranchTaken" = F ∧
   (branch_witness w).regstate.int_reg "SEE" = -1` by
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

val witness_exec_tac = aslEvalLib.exec_step_tac (rand o lhs)
val witness_start_tac =
  strip_tac >>
  rule_assum_tac (SIMP_RULE (srw_ss()) [armv9_typesTheory.SEE_ref_def,
    armv9_typesTheory.BranchTaken_ref_def]) >>
  PURE_REWRITE_TAC [asl_execute_def]

Triviality witness_xa_flag:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ⇒
  IMAGE FST (asl_execute 0xd500403fw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_default_hint:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ⇒
  IMAGE FST (asl_execute 0xd50322bfw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_wfe:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ a.regstate.bitvector_1_reg "EventRegister" = 1w ∧
  a.regstate.bitvector_64_reg "SCTLR_EL1" = 0x4054400w ∧
  ¬a.regstate.bool_reg "InGuardedPage" ∧ a.regstate.bitvector_64_reg "HCR_EL2" = 0w ⇒
  IMAGE FST (asl_execute 0xd503205fw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED


Triviality witness_gcs_sysl_succeeds:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 1w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = w ∧
  (w = 0xd52b7720w ∨ w = 0xd52b7760w) ⇒
  IMAGE FST (asl_execute w a) = {Value ()}
Proof
  strip_tac >>
  rule_assum_tac (SIMP_RULE (srw_ss()) [armv9_typesTheory.SEE_ref_def,
    armv9_typesTheory.BranchTaken_ref_def]) >>
  gvs[] >> PURE_REWRITE_TAC [asl_execute_def] >>
  aslEvalLib.exec_step_tac (rand o lhs) >> aslEvalLib.exec_step_tac (rand o lhs) >>
  aslEvalLib.exec_step_tac (rand o lhs) >> aslEvalLib.exec_step_tac (rand o lhs) >>
  aslEvalLib.exec_step_tac (rand o lhs) >> aslEvalLib.exec_step_tac (rand o lhs) >>
  aslEvalLib.exec_step_tac (rand o lhs) >> aslEvalLib.exec_step_tac (rand o lhs) >>
  aslEvalLib.exec_step_tac (rand o lhs) >> aslEvalLib.exec_step_tac (rand o lhs) >>
  aslEvalLib.exec_step_tac (rand o lhs) >> aslEvalLib.exec_step_tac (rand o lhs) >>
  aslEvalLib.exec_step_tac (rand o lhs) >> aslEvalLib.exec_step_tac (rand o lhs) >>
  aslEvalLib.exec_step_tac (rand o lhs) >> aslEvalLib.exec_step_tac (rand o lhs) >>
  simp[]
QED


val _ = aslEvalLib.exec_compset := computeLib.copy aslEvalLib.exec_cmp

val witness_exec_tac = aslEvalLib.exec_step_tac (rand o lhs)
val witness_start_tac =
  strip_tac >>
  rule_assum_tac (SIMP_RULE (srw_ss()) [armv9_typesTheory.SEE_ref_def,
    armv9_typesTheory.BranchTaken_ref_def]) >>
  PURE_REWRITE_TAC [asl_execute_def]

Triviality witness_axflag:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd500405fw ⇒
  IMAGE FST (asl_execute 0xd500405fw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_cfinv:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd500401fw ⇒
  IMAGE FST (asl_execute 0xd500401fw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_clrex:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd5033f5fw ⇒
  IMAGE FST (asl_execute 0xd5033f5fw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_dmb:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd5033fbfw ⇒
  IMAGE FST (asl_execute 0xd5033fbfw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_dsb:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd5033f9fw ⇒
  IMAGE FST (asl_execute 0xd5033f9fw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_dsb_nxs:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd503323fw ⇒
  IMAGE FST (asl_execute 0xd503323fw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_isb:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd5033fdfw ⇒
  IMAGE FST (asl_execute 0xd5033fdfw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

val _ = aslEvalLib.exec_compset := computeLib.copy aslEvalLib.exec_cmp

val _ = computeLib.add_thms
  [bitstringTheory.bitify_def, numposrepTheory.l2n_def] (!aslEvalLib.exec_compset)
val witness_exec_tac = aslEvalLib.exec_step_tac (rand o lhs)
val witness_start_tac =
  strip_tac >>
  `a.regstate.vector_259_bool_reg "FeatureImpl" = features_of asl_profile_v94` by
    fs[arm64_asl_full_def, armv9_typesTheory.FeatureImpl_ref_def] >>
  rule_assum_tac (PURE_REWRITE_RULE [asl_features_v94_eq]) >>
  rule_assum_tac (SIMP_RULE (srw_ss()) [armv9_typesTheory.SEE_ref_def,
    armv9_typesTheory.BranchTaken_ref_def]) >>
  PURE_REWRITE_TAC [asl_execute_def]

Triviality witness_sb:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd50330ffw ⇒
  IMAGE FST (asl_execute 0xd50330ffw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_btic:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd503245fw ⇒
  IMAGE FST (asl_execute 0xd503245fw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_chkfeat:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd503251fw ⇒
  IMAGE FST (asl_execute 0xd503251fw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_clrbhb:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd50322dfw ⇒
  IMAGE FST (asl_execute 0xd50322dfw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_csdb:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd503229fw ⇒
  IMAGE FST (asl_execute 0xd503229fw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_dgh:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd50320dfw ⇒
  IMAGE FST (asl_execute 0xd50320dfw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_esb:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
  a.regstate.bitvector_64_reg "SCTLR_EL1" = 0x4054400w ∧
  (a.regstate.ProcState_reg "PSTATE").ProcState_A = 0w ∧
  a.regstate.bitvector_32_reg "_EDSCR" = 2w ∧
  a.regstate.bitvector_64_reg "MDCCSR_EL0" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd503221fw ⇒
  IMAGE FST (asl_execute 0xd503221fw a) = {Value ()}
Proof
  witness_start_tac >>
  `(a.regstate.ProcState_reg "PSTATE").ProcState_EL = 0w` by
    fs[arm64_asl_full_def, arm64_asl_config_def, armv9_typesTheory.PSTATE_ref_def] >>
  Cases_on `(ARB:bool)` >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

val _ = aslEvalLib.exec_compset := computeLib.copy aslEvalLib.exec_cmp

val witness_exec_tac = aslEvalLib.exec_step_tac (rand o lhs)
val witness_start_tac =
  strip_tac >>
  rule_assum_tac (SIMP_RULE (srw_ss()) [armv9_typesTheory.SEE_ref_def,
    armv9_typesTheory.BranchTaken_ref_def]) >>
  PURE_REWRITE_TAC [asl_execute_def]

Triviality witness_gcsb:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd503227fw ⇒
  IMAGE FST (asl_execute 0xd503227fw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_psb:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd503223fw ⇒
  IMAGE FST (asl_execute 0xd503223fw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_sev:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd503209fw ⇒
  IMAGE FST (asl_execute 0xd503209fw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_sevl:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd50320bfw ⇒
  IMAGE FST (asl_execute 0xd50320bfw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_tsb:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd503225fw ⇒
  IMAGE FST (asl_execute 0xd503225fw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_yield:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd503203fw ⇒
  IMAGE FST (asl_execute 0xd503203fw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

val _ = aslEvalLib.exec_compset := computeLib.copy aslEvalLib.exec_cmp

val witness_exec_tac = aslEvalLib.exec_step_tac (rand o lhs)
val witness_start_tac =
  strip_tac >>
  rule_assum_tac (SIMP_RULE (srw_ss()) [armv9_typesTheory.SEE_ref_def,
    armv9_typesTheory.BranchTaken_ref_def]) >>
  PURE_REWRITE_TAC [asl_execute_def]

Triviality witness_wfi:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCTLR_EL1" = 0x4054400w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_1_reg "EventRegister" = 1w ∧
  (a.regstate.ProcState_reg "PSTATE").ProcState_Z = 0w ∧
  a.regstate.bitvector_64_reg "R0" = 0x1000000w ∧ a.regstate.bitvector_64_reg "R30" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd503207fw ⇒
  IMAGE FST (asl_execute 0xd503207fw a) = {Value ()}
Proof
  witness_start_tac >> Cases_on `(ARB:bool)` >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_wfet:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCTLR_EL1" = 0x4054400w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_1_reg "EventRegister" = 1w ∧
  (a.regstate.ProcState_reg "PSTATE").ProcState_Z = 0w ∧
  a.regstate.bitvector_64_reg "R0" = 0x1000000w ∧ a.regstate.bitvector_64_reg "R30" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd5031000w ⇒
  IMAGE FST (asl_execute 0xd5031000w a) = {Value ()}
Proof
  witness_start_tac >> Cases_on `(ARB:bool)` >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_wfit:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCTLR_EL1" = 0x4054400w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_1_reg "EventRegister" = 1w ∧
  (a.regstate.ProcState_reg "PSTATE").ProcState_Z = 0w ∧
  a.regstate.bitvector_64_reg "R0" = 0x1000000w ∧ a.regstate.bitvector_64_reg "R30" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd5031020w ⇒
  IMAGE FST (asl_execute 0xd5031020w a) = {Value ()}
Proof
  witness_start_tac >> Cases_on `(ARB:bool)` >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

val _ = aslEvalLib.exec_compset := computeLib.copy aslEvalLib.exec_cmp

val witness_exec_tac = aslEvalLib.exec_step_tac (rand o lhs)
val witness_start_tac =
  strip_tac >>
  `a.regstate.vector_259_bool_reg "FeatureImpl" = features_of asl_profile_v94` by
    fs[arm64_asl_full_def, armv9_typesTheory.FeatureImpl_ref_def] >>
  rule_assum_tac (PURE_REWRITE_RULE [asl_features_v94_eq]) >>
  rule_assum_tac (SIMP_RULE (srw_ss()) [armv9_typesTheory.SEE_ref_def,
    armv9_typesTheory.BranchTaken_ref_def]) >>
  PURE_REWRITE_TAC [asl_execute_def]

val select_table_entry =
  let
    val select = RATOR_CONV (RATOR_CONV (RAND_CONV EVAL)) THENC
      PURE_ONCE_REWRITE_CONV [COND_CLAUSES]
    fun walk 0 term = REFL term
      | walk n term =
          if is_cond term then
            let val step = select term
            in TRANS step (walk (n - 1) (rhs (concl step))) end
          else REFL term
  in CONV_TAC (LHS_CONV (walk 64)) end

Triviality read_nzcv:
  AArch64_AutoGen_SysRegRead el 3w 3w 4w 0w 2w t =
    NZCV_SysRegRead_66dd3f91dc048279 el 3w 3w 4w 0w 2w t
Proof
  PURE_ONCE_REWRITE_TAC [armv9_p15Theory.AArch64_AutoGen_SysRegRead_def] >>
  select_table_entry >> select_table_entry >> select_table_entry >>
  select_table_entry >> select_table_entry >> select_table_entry >>
  select_table_entry >> select_table_entry >> select_table_entry >>
  select_table_entry >> select_table_entry >> simp[]
QED

Triviality write_nzcv:
  AArch64_AutoGen_SysRegWrite el 3w 3w 4w 0w 2w t =
    NZCV_SysRegWrite_a24ec14709a57410 el 3w 3w 4w 0w 2w t
Proof
  PURE_ONCE_REWRITE_TAC [armv9_p18Theory.AArch64_AutoGen_SysRegWrite_def] >>
  select_table_entry >> select_table_entry >> select_table_entry >>
  select_table_entry >> select_table_entry >> select_table_entry >>
  select_table_entry >> select_table_entry >> select_table_entry >>
  select_table_entry >> select_table_entry >> simp[]
QED

val _ = aslEvalLib.exec_compset := aslEvalLib.exec_cmp_with
  [``AArch64_AutoGen_SysRegRead``, ``AArch64_AutoGen_SysRegWrite``] I

Triviality witness_mrs:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCTLR_EL1" = 0x4054400w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 1w ∧
  a.regstate.bitvector_64_reg "TCR_EL1" = 0x00100010w ∧
  a.regstate.bitvector_1_reg "EventRegister" = 1w ∧
  (a.regstate.ProcState_reg "PSTATE").ProcState_Z = 0w ∧
  a.regstate.bitvector_64_reg "R0" = 0x1000000w ∧ a.regstate.bitvector_64_reg "R30" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd53b4200w ⇒
  IMAGE FST (asl_execute 0xd53b4200w a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  Cases_on `(ARB:bool)` >>
  rewrite_tac[integer_wordTheory.i2w_pos, read_nzcv] >>
  simp_tac (bool_ss ++ wordsLib.WORD_GROUND_ss ++ intSimps.INT_REDUCE_ss) [read_nzcv] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  REPEAT (CHANGED_TAC witness_exec_tac) >> simp[]
QED


val sysreg_number_facts = map EVAL
  [``integer_subrange 3 1 0 : word2``, ``integer_subrange 3 2 0 : word3``,
   ``integer_subrange 4 3 0 : word4``, ``integer_subrange 0 2 0 : word3``,
   ``integer_subrange 2 3 0 : word4``]

Triviality witness_msr_reg:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCTLR_EL1" = 0x4054400w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
  a.regstate.bitvector_64_reg "MDCR_EL2" = 1w ∧
  a.regstate.bitvector_32_reg "MDCR_EL3" = 0w ∧
  a.regstate.int_reg "NUM_PMU_COUNTERS" = 1 ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 1w ∧
  a.regstate.bitvector_64_reg "TCR_EL1" = 0x00100010w ∧
  a.regstate.bitvector_1_reg "EventRegister" = 1w ∧
  (a.regstate.ProcState_reg "PSTATE").ProcState_Z = 0w ∧
  a.regstate.bitvector_64_reg "R0" = 0x1000000w ∧ a.regstate.bitvector_64_reg "R30" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd51b4200w ⇒
  IMAGE FST (asl_execute 0xd51b4200w a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  Cases_on `(ARB:bool)` >>
  rewrite_tac(integer_wordTheory.i2w_pos :: write_nzcv :: sysreg_number_facts) >>
  simp_tac (bool_ss ++ wordsLib.WORD_GROUND_ss ++ intSimps.INT_REDUCE_ss) [write_nzcv] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED


Triviality witness_msr_imm:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCTLR_EL1" = 0x4054400w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 1w ∧
  a.regstate.bitvector_64_reg "TCR_EL1" = 0x00100010w ∧
  a.regstate.bitvector_1_reg "EventRegister" = 1w ∧
  (a.regstate.ProcState_reg "PSTATE").ProcState_Z = 0w ∧
  a.regstate.bitvector_64_reg "R0" = 0x1000000w ∧ a.regstate.bitvector_64_reg "R30" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd503415fw ⇒
  IMAGE FST (asl_execute 0xd503415fw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  Cases_on `(ARB:bool)` >>
  rewrite_tac(integer_wordTheory.i2w_pos :: write_nzcv :: sysreg_number_facts) >>
  simp_tac (bool_ss ++ wordsLib.WORD_GROUND_ss ++ intSimps.INT_REDUCE_ss) [write_nzcv] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED


Triviality witness_sys_cfp:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCTLR_EL1" = 0x400w ∧
  a.regstate.bitvector_64_reg "HFGITR_EL2" = 0w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 1w ∧
  a.regstate.bitvector_64_reg "TCR_EL1" = 0x00100010w ∧
  a.regstate.bitvector_1_reg "EventRegister" = 1w ∧
  (a.regstate.ProcState_reg "PSTATE").ProcState_Z = 0w ∧
  a.regstate.bitvector_64_reg "R0" = 0x1000000w ∧ a.regstate.bitvector_64_reg "R30" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd50b7380w ⇒
  IMAGE FST (asl_execute 0xd50b7380w a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  Cases_on `(ARB:bool)` >>
  rewrite_tac(integer_wordTheory.i2w_pos :: write_nzcv :: sysreg_number_facts) >>
  simp_tac (bool_ss ++ wordsLib.WORD_GROUND_ss ++ intSimps.INT_REDUCE_ss) [write_nzcv] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp(write_nzcv :: bitstringTheory.bitify_def :: numposrepTheory.l2n_def :: sysreg_number_facts) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED


val _ = aslEvalLib.exec_compset := computeLib.copy aslEvalLib.exec_cmp

val _ = computeLib.add_thms
  [bitstringTheory.bitify_def, numposrepTheory.l2n_def] (!aslEvalLib.exec_compset)
val witness_exec_tac = aslEvalLib.exec_step_tac (rand o lhs)
val witness_start_tac =
  strip_tac >>
  `a.regstate.vector_259_bool_reg "FeatureImpl" = features_of asl_profile_v94` by
    fs[arm64_asl_full_def, armv9_typesTheory.FeatureImpl_ref_def] >>
  rule_assum_tac (PURE_REWRITE_RULE [asl_features_v94_eq]) >>
  rule_assum_tac (SIMP_RULE (srw_ss()) [armv9_typesTheory.SEE_ref_def,
    armv9_typesTheory.BranchTaken_ref_def]) >>
  PURE_REWRITE_TAC [asl_execute_def]

Triviality evaluated_bit_zero:
  (l2n 2 (bitify [] [F]) MOD 2 = 1 ⇔ F) ∧
  (l2n 2 (bitify [] [T]) MOD 2 = 1 ⇔ T)
Proof
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def]
QED

Triviality witness_autia:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCTLR_EL1" = 0x4054400w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0x80000000w ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_64_reg "TCR_EL1" = 0x00100010w ∧
  a.regstate.bitvector_1_reg "EventRegister" = 1w ∧
  (a.regstate.ProcState_reg "PSTATE").ProcState_Z = 0w ∧
  a.regstate.bitvector_64_reg "R0" = 0x1000000w ∧ a.regstate.bitvector_64_reg "R30" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd503219fw ⇒
  IMAGE FST (asl_execute 0xd503219fw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_autib:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCTLR_EL1" = 0x4054400w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0x80000000w ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_64_reg "TCR_EL1" = 0x00100010w ∧
  a.regstate.bitvector_1_reg "EventRegister" = 1w ∧
  (a.regstate.ProcState_reg "PSTATE").ProcState_Z = 0w ∧
  a.regstate.bitvector_64_reg "R0" = 0x1000000w ∧ a.regstate.bitvector_64_reg "R30" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd50321dfw ⇒
  IMAGE FST (asl_execute 0xd50321dfw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_pacia:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCTLR_EL1" = 0x4054400w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0x80000000w ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_64_reg "TCR_EL1" = 0x00100010w ∧
  a.regstate.bitvector_1_reg "EventRegister" = 1w ∧
  (a.regstate.ProcState_reg "PSTATE").ProcState_Z = 0w ∧
  a.regstate.bitvector_64_reg "R0" = 0x1000000w ∧ a.regstate.bitvector_64_reg "R30" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd503211fw ⇒
  IMAGE FST (asl_execute 0xd503211fw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_pacib:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCTLR_EL1" = 0x4054400w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0x80000000w ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_64_reg "TCR_EL1" = 0x00100010w ∧
  a.regstate.bitvector_1_reg "EventRegister" = 1w ∧
  (a.regstate.ProcState_reg "PSTATE").ProcState_Z = 0w ∧
  a.regstate.bitvector_64_reg "R0" = 0x1000000w ∧ a.regstate.bitvector_64_reg "R30" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd503215fw ⇒
  IMAGE FST (asl_execute 0xd503215fw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED


Triviality replicate_zero_address:
  (replicate_bits (0w:word1) (64:int) : word64) = 0w
Proof
  EVAL_TAC
QED


Triviality replicate_xpac_address:
  (replicate_bits (vec_of_bits [access_vec_dec (0w:word64) 55] : word1) 64 : word64) = 0w
Proof
  EVAL_TAC
QED

val _ = aslEvalLib.exec_compset := aslEvalLib.exec_cmp_with
  [``replicate_bits``, ``AArch64_GetS1TTWParams``] (fn cs => computeLib.add_thms
    [replicate_xpac_address, replicate_zero_address, bitstringTheory.bitify_def, numposrepTheory.l2n_def] cs)


val xpac_compset = aslEvalLib.exec_cmp_with
  [``replicate_bits``] (fn cs => computeLib.add_thms
    [bitstringTheory.bitify_def, numposrepTheory.l2n_def] cs)

val _ = aslEvalLib.exec_compset := aslEvalLib.exec_cmp
val xpac_compiled_zero =
  REWRITE_RULE [combinTheory.I_THM]
    (TRANS (SYM (aslEvalLib.EXEC (lhs (concl replicate_xpac_address)))) replicate_xpac_address)
val _ = aslEvalLib.exec_compset := aslEvalLib.exec_cmp_with
  [``AArch64_GetS1TTWParams``] I

Triviality witness_xpac:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCTLR_EL1" = 0x4054400w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0x80000000w ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_64_reg "TCR_EL1" = 0x00100010w ∧
  a.regstate.bitvector_1_reg "EventRegister" = 1w ∧
  (a.regstate.ProcState_reg "PSTATE").ProcState_Z = 0w ∧
  a.regstate.bitvector_64_reg "R0" = 0x1000000w ∧ a.regstate.bitvector_64_reg "R30" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd50320ffw ⇒
  IMAGE FST (asl_execute 0xd50320ffw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  PURE_REWRITE_TAC [replicate_xpac_address, replicate_zero_address] >>
  PURE_REWRITE_TAC [xpac_compiled_zero] >>
  (fn goal => (aslEvalLib.exec_compset := xpac_compset; ALL_TAC goal)) >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

val _ = aslEvalLib.exec_compset := computeLib.copy aslEvalLib.exec_cmp

val _ = computeLib.add_thms
  [bitstringTheory.bitify_def, numposrepTheory.l2n_def] (!aslEvalLib.exec_compset)
val witness_exec_tac = aslEvalLib.exec_step_tac (rand o lhs)
val witness_start_tac =
  strip_tac >>
  `a.regstate.vector_259_bool_reg "FeatureImpl" = features_of asl_profile_v94` by
    fs[arm64_asl_full_def, armv9_typesTheory.FeatureImpl_ref_def] >>
  rule_assum_tac (PURE_REWRITE_RULE [asl_features_v94_eq]) >>
  rule_assum_tac (SIMP_RULE (srw_ss()) [armv9_typesTheory.SEE_ref_def,
    armv9_typesTheory.BranchTaken_ref_def]) >>
  PURE_REWRITE_TAC [asl_execute_def]

Triviality evaluated_bit_zero:
  (l2n 2 (bitify [] [F]) MOD 2 = 1 ⇔ F) ∧
  (l2n 2 (bitify [] [T]) MOD 2 = 1 ⇔ T)
Proof
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def]
QED

Triviality witness_bc_cond:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCTLR_EL1" = 0x4054400w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0x80000000w ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_64_reg "TCR_EL1" = 0x00100010w ∧
  a.regstate.bitvector_1_reg "EventRegister" = 1w ∧
  (a.regstate.ProcState_reg "PSTATE").ProcState_Z = 0w ∧
  a.regstate.bitvector_64_reg "R0" = 0x1000000w ∧ a.regstate.bitvector_64_reg "R30" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0x54000010w ⇒
  IMAGE FST (asl_execute 0x54000010w a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp_tac (srw_ss()) [arm64IsaTheory.condition_holds_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_bra:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCTLR_EL1" = 0x4054400w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0x80000000w ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_64_reg "TCR_EL1" = 0x00100010w ∧
  a.regstate.bitvector_1_reg "EventRegister" = 1w ∧
  (a.regstate.ProcState_reg "PSTATE").ProcState_Z = 0w ∧
  a.regstate.bitvector_64_reg "R0" = 0x1000000w ∧ a.regstate.bitvector_64_reg "R30" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd61f081fw ⇒
  IMAGE FST (asl_execute 0xd61f081fw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_blra:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCTLR_EL1" = 0x4054400w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0x80000000w ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_64_reg "TCR_EL1" = 0x00100010w ∧
  a.regstate.bitvector_1_reg "EventRegister" = 1w ∧
  (a.regstate.ProcState_reg "PSTATE").ProcState_Z = 0w ∧
  a.regstate.bitvector_64_reg "R0" = 0x1000000w ∧ a.regstate.bitvector_64_reg "R30" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd63f081fw ⇒
  IMAGE FST (asl_execute 0xd63f081fw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_reta:
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧
  ¬BranchTaken_ref.read_from a.regstate ∧ ¬a.regstate.bool_reg "InGuardedPage" ∧
  a.regstate.bitvector_64_reg "SCTLR_EL1" = 0x4054400w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0x80000000w ∧
  a.regstate.bitvector_64_reg "SCR_EL3" = 0x401w ∧
  a.regstate.bitvector_64_reg "TCR_EL1" = 0x00100010w ∧
  a.regstate.bitvector_1_reg "EventRegister" = 1w ∧
  (a.regstate.ProcState_reg "PSTATE").ProcState_Z = 0w ∧
  a.regstate.bitvector_64_reg "R0" = 0x1000000w ∧ a.regstate.bitvector_64_reg "R30" = 0w ∧
  a.regstate.bitvector_32_reg "__ThisInstr" = 0xd65f0bffw ⇒
  IMAGE FST (asl_execute 0xd65f0bffw a) = {Value ()}
Proof
  witness_start_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  (PURE_REWRITE_TAC [evaluated_bit_zero, COND_CLAUSES] >> witness_exec_tac) >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[bitstringTheory.bitify_def, numposrepTheory.l2n_def] >>
  witness_exec_tac >> witness_exec_tac >> witness_exec_tac >>
  simp[]
QED

Triviality witness_outcome_member:
  IMAGE FST (asl_execute w (branch_witness w)) = {Value ()} ⇒
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  strip_tac >>
  SUBGOAL_THEN ``Value () ∈ IMAGE FST (asl_execute w (branch_witness w))``
    (mp_tac o REWRITE_RULE [pred_setTheory.IN_IMAGE])
    >- asm_rewrite_tac [pred_setTheory.IN_SING] >>
  rpt strip_tac >> PairCases_on `x` >> gvs[] >>
  drule_then (ACCEPT_TAC o SIMP_RULE (srw_ss()) []) branch_witness_step
QED

Theorem asl_branch_exc_sys_witnesses:
  MEM w [
     0xd500403fw; 0xd50322bfw; 0xd503205fw; 0xd500405fw;
     0xd500401fw; 0xd5033f5fw; 0xd5033fbfw; 0xd5033f9fw;
     0xd503323fw; 0xd5033fdfw; 0xd50330ffw; 0xd503245fw;
     0xd503251fw; 0xd50322dfw; 0xd503229fw; 0xd50320dfw;
     0xd503221fw; 0xd503227fw; 0xd503223fw; 0xd503209fw;
     0xd50320bfw; 0xd503225fw; 0xd503203fw; 0xd503207fw;
     0xd5031000w; 0xd5031020w; 0xd53b4200w; 0xd51b4200w;
     0xd503415fw; 0xd50b7380w; 0xd503219fw; 0xd50321dfw;
     0xd503211fw; 0xd503215fw; 0xd50320ffw; 0x54000010w;
     0xd61f081fw; 0xd63f081fw; 0xd65f0bffw; 0xd52b7720w;
     0xd52b7760w] ⇒
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  strip_tac >> irule witness_outcome_member >>
  pop_assum mp_tac >> simp_tac (srw_ss()) [] >> strip_tac >>
  gvs[] >>
  FIRST (map irule
    [witness_xa_flag, witness_default_hint, witness_wfe, witness_axflag,
     witness_cfinv, witness_clrex, witness_dmb, witness_dsb,
     witness_dsb_nxs, witness_isb, witness_sb, witness_btic,
     witness_chkfeat, witness_clrbhb, witness_csdb, witness_dgh,
     witness_esb, witness_gcsb, witness_psb, witness_sev,
     witness_sevl, witness_tsb, witness_yield, witness_wfi,
     witness_wfet, witness_wfit, witness_mrs, witness_msr_reg,
     witness_msr_imm, witness_sys_cfp, witness_autia, witness_autib,
     witness_pacia, witness_pacib, witness_xpac, witness_bc_cond,
     witness_bra, witness_blra, witness_reta, witness_gcs_sysl_succeeds]) >>
  simp[branch_witness_full, branch_witness_registers] >> EVAL_TAC >>
  simp[wordsTheory.dimword_32, wordsTheory.dimword_64]
QED
