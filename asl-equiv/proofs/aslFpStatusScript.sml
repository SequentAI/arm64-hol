Theory aslFpStatus
Ancestors aslFpControl words

Definition fpsr_sticky_def:
  fpsr_sticky mask (a:regstate sequential_state) =
    a with regstate := FPSR_ref.write_to
      ((FPSR_ref.read_from a.regstate) with FPSR_Type_bits :=
        (FPSR_ref.read_from a.regstate).FPSR_Type_bits || mask) a.regstate
End

Theorem fpsr_sticky_zero:
  fpsr_sticky 0w a = a
Proof
  simp[fpsr_sticky_def, armv9_typesTheory.FPSR_ref_def, wordsTheory.WORD_OR_CLAUSES] >>
  `(λreg. if reg = "FPSR" then a.regstate.bitvector_64_reg "FPSR"
          else a.regstate.bitvector_64_reg reg) = a.regstate.bitvector_64_reg` by
    (simp[FUN_EQ_THM] >> gen_tac >> COND_CASES_TAC >> simp[]) >>
  simp[]
QED

Theorem fpsr_sticky_or:
  fpsr_sticky bits2 (fpsr_sticky bits1 a) = fpsr_sticky (bits1 || bits2) a
Proof
  simp[fpsr_sticky_def, armv9_typesTheory.FPSR_ref_def, wordsTheory.WORD_OR_ASSOC] >>
  AP_TERM_TAC >> AP_TERM_TAC >> simp[FUN_EQ_THM] >>
  gen_tac >> COND_CASES_TAC >> simp[]
QED

Theorem fpsr_sticky_mode:
  (PSTATE_ref.read_from (fpsr_sticky mask a).regstate).ProcState_nRW =
    (PSTATE_ref.read_from a.regstate).ProcState_nRW
Proof
  simp[fpsr_sticky_def, armv9_typesTheory.FPSR_ref_def, armv9_typesTheory.PSTATE_ref_def]
QED

Theorem aarch64_sticky:
  HaveAArch64 () a = {(Value T,a)} ⇒
  HaveAArch64 () (fpsr_sticky mask a) = {(Value T,fpsr_sticky mask a)}
Proof
  simp[armv9_p1Theory.HaveAArch64_def, armv9_p1Theory.IsFeatureImplemented_def,
    sail2_monadic_combinatorsTheory.or_boolM_def,
    sail2_concurrency_interfaceTheory.bind_def,
    sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.readS_def,
    sail2_state_monadTheory.read_regS_def, sail2_state_monadTheory.returnS_def,
    sail2_state_monadTheory.state_result_case_def, pairTheory.pair_case_def,
    armv9_typesTheory.FeatureImpl_ref_def] >>
  simp_tac (srw_ss()) [fpsr_sticky_def, armv9_typesTheory.FPSR_ref_def] >>
  qmatch_goalsub_abbrev_tac `access_list_dec features (num_of_Feature FEAT_AA64EL0)` >>
  Cases_on `access_list_dec features (num_of_Feature FEAT_AA64EL0)` >>
  Cases_on `access_list_dec features (num_of_Feature FEAT_AA64EL1)` >>
  Cases_on `access_list_dec features (num_of_Feature FEAT_AA64EL2)` >>
  Cases_on `access_list_dec features (num_of_Feature FEAT_AA64EL3)` >>
  asm_simp_tac (srw_ss()) [sail2_state_monadTheory.bindS_def,
    sail2_state_monadTheory.returnS_def, sail2_state_monadTheory.state_result_case_def,
    pairTheory.pair_case_def]
QED

Theorem fpsr_sticky_return:
  bindS (read_regS FPSR_ref) (λfpsr.
    seqS (write_regS FPSR_ref (fpsr with FPSR_Type_bits := fpsr.FPSR_Type_bits || mask))
      (returnS result)) a = {(Value result,fpsr_sticky mask a)}
Proof
  simp[fpsr_sticky_def, sail2_state_monadTheory.read_regS_def,
    sail2_state_monadTheory.write_regS_def, sail2_state_monadTheory.readS_def,
    sail2_state_monadTheory.updateS_def, sail2_state_monadTheory.seqS_def,
    sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def]
QED

Theorem fp_exception_sticky:
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ∧
  HaveAArch64 () a = {(Value T,a)} ⇒
  FPProcessException exc <|FPCRType_bits := 0w|> a =
    {(Value (), fpsr_sticky
      (case exc of FPExc_InvalidOp => 1w | FPExc_DivideByZero => 2w |
        FPExc_Overflow => 4w | FPExc_Underflow => 8w |
        FPExc_Inexact => 16w | FPExc_InputDenorm => 128w) a)}
Proof
  disch_then (fn hyp => PURE_REWRITE_TAC [MATCH_MP fp_process_exception_untrapped hyp]) >>
  simp[fpsr_sticky_def, sail2_state_monadTheory.write_regS_def,
    sail2_state_monadTheory.updateS_def, sail2_state_monadTheory.returnS_def]
QED

Theorem mask_sticky:
  ((mask:word64) && 0x9fw = mask) ⇒
  0x9fw && (mask || bits) = (0x9fw && bits) || mask ∧
  0x9fw && (bits || mask) = (0x9fw && bits) || mask
Proof
  blastLib.BBLAST_TAC
QED

Theorem fpsr_mask_or:
  0x9fw && (x:word64) = 0x9fw && y ⇒
  0x9fw && (bits || x) = 0x9fw && (y || bits)
Proof
  blastLib.BBLAST_TAC
QED
