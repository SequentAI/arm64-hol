Theory aslCompleteFpsimdWitness
Ancestors aslCompleteCommon aslCompleteFpsimdDecode aslNonVacuity aslDecodeNonVacuity
Libs aslEvalLib wordsLib

Definition fpsimd_witness_state_def:
  fpsimd_witness_state w value = (decode_witness w) with vregs := K value
End

Definition fpsimd_witness_def:
  fpsimd_witness w value =
    asl_witness (features_of asl_profile_v94) (fpsimd_witness_state w value)
      with regstate updated_by
        (λrs. rs with int_reg := rs.int_reg⦇"SEE" ↦ -1⦈)
End

Theorem fpsimd_witness_config:
  state_rel (fpsimd_witness_state w value) (fpsimd_witness w value) ∧
  arm64_asl_full (fpsimd_witness w value) ∧
  SEE_ref.read_from (fpsimd_witness w value).regstate = -1 ∧
  ¬BranchTaken_ref.read_from (fpsimd_witness w value).regstate
Proof
  PURE_REWRITE_TAC [fpsimd_witness_def] >>
  qabbrev_tac `a = asl_witness (features_of asl_profile_v94) (fpsimd_witness_state w value)` >>
  `state_rel (fpsimd_witness_state w value) a ∧ arm64_asl_config a ∧
   FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94` by
    simp[Abbr`a`, asl_witness_config] >>
  `a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
    a.regstate.bitvector_64_reg "FPCR" = 0w ∧
    ¬a.regstate.bool_reg "__BranchTaken"` by
    simp[Abbr`a`, asl_witness_def, witness_x64_def, fpsimd_witness_state_def, decode_witness_def] >>
  conj_tac >- fs[state_rel_def, gpr_rel_def, vreg_rel_def, flag_rel_def,
    armv9_typesTheory.PC_ref_def, armv9_typesTheory.SP_EL0_ref_def,
    armv9_typesTheory.FPCR_ref_def, armv9_typesTheory.FPSR_ref_def,
    armv9_typesTheory.PSTATE_ref_def, armv9_typesTheory.Z_ref_def] >>
  fs (aslEvalLib.rel_simps @ [armv9_typesTheory.SEE_ref_def,
       armv9_typesTheory.BranchTaken_ref_def, EVAL ``word_bit 34 (0w:word64)``])
QED

Theorem fpsimd_execute_witness_step:
  Value () ∈ IMAGE FST (asl_execute w (fpsimd_witness w value)) ⇒
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  strip_tac >>
  `∃result. (Value (),result) ∈ asl_execute w (fpsimd_witness w value)` by
    (qpat_x_assum `_ ∈ IMAGE FST _` mp_tac >>
     simp[pred_setTheory.IN_IMAGE, pairTheory.EXISTS_PROD]) >>
  `(fpsimd_witness_state w value).pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 (fpsimd_witness_state w value)
      (fpsimd_witness_state w value).pc` by EVAL_TAC >>
  `fetch functional_storage (fpsimd_witness_state w value) = w` by
    (EVAL_TAC >> blastLib.BBLAST_TAC) >>
  `∃t. (Value (),t) ∈ arm64_asl_next (fpsimd_witness w value)` by
    (irule (Q.INST [`s` |-> `fpsimd_witness_state w value`] asl_execute_witness_step) >>
     simp_tac bool_ss [fpsimd_witness_config] >>
     qexistsl_tac [`value`, `w`, `result`] >>
     asm_simp_tac bool_ss [fpsimd_witness_config] >>
     rpt conj_tac >> EVAL_TAC >> blastLib.BBLAST_TAC) >>
  qexistsl_tac [`fpsimd_witness_state w value`, `fpsimd_witness w value`, `t`] >>
  asm_simp_tac bool_ss [fpsimd_witness_config] >>
  rpt conj_tac >> EVAL_TAC >> blastLib.BBLAST_TAC
QED

Theorem fpsimd_witness_step:
  ((27 >< 25) w : word3) = 7w ∧
  Value () ∈ IMAGE FST
    (DecodeA64_DataProcFPSIMD (w2ui (PC_ref.read_from (fpsimd_witness w value).regstate))
      w (fpsimd_witness w value)) ⇒
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  strip_tac >>
  irule fpsimd_execute_witness_step >>
  qexists_tac `value` >>
  fs[pred_setTheory.IN_IMAGE, pairTheory.EXISTS_PROD] >>
  metis_tac[asl_execute_of_decode_value, asl_dispatch_fpsimd, fpsimd_witness_config,
            arm64_asl_full_def]
QED

Theorem fpsimd_is_zero_word:
  IsZero (x:α word) ⇔ x = 0w
Proof
  simp[armv9_p1Theory.IsZero_def, sail2_operators_mwordsTheory.zeros_def]
QED

Theorem fpsimd_rounding_threshold:
  ¬((0:real) > 5 / 10) ∧ ¬((0:real) > 1 / 2)
Proof
  simp[realTheory.real_gt, realTheory.REAL_NOT_LT, realTheory.REAL_LE_RDIV_EQ]
QED
