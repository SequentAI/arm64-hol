Theory aslCompleteFpsimdFp16NonVacuity1
Ancestors aslCompleteFpsimdWitness aslCompleteFpsimdPending intreal
Libs aslCompleteFpsimdWitnessLib

open aslCompleteFpsimdWitnessLib

Theorem asl_fpsimd_fp16_witnesses_1:
  w ∈ {0x0ef8f800w; 0x2ef8f800w; 0x5e30d800w; 0x5ef8d800w; 0x0ef8d800w;
      0x7ef8c800w; 0x2ef8c800w; 0x5ef8c800w; 0x0ef8c800w; 0x7ef8d800w;
      0x2ef8d800w; 0x5ef8e800w; 0x0ef8e800w; 0x5e79c800w; 0x0e79c800w;
      0x7e79c800w} ⇒
  asl_fpsimd_fp16_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  simp_tac bool_ss [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] >>
  strip_tac >> pop_assum SUBST_ALL_TAC >|
  [
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    eval_fp16 >> simplify_result >> eval_fp16 >> simplify_result >>
    REFL_TAC
  ]
QED
