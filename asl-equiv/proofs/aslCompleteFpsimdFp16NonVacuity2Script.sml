Theory aslCompleteFpsimdFp16NonVacuity2
Ancestors aslCompleteFpsimdWitness aslCompleteFpsimdPending intreal
Libs aslCompleteFpsimdWitnessLib

open aslCompleteFpsimdWitnessLib

Theorem asl_fpsimd_fp16_witnesses_2:
  w ∈ {0x2e79c800w; 0x5e79b800w; 0x0e79b800w; 0x7e79b800w; 0x2e79b800w;
      0x5e79a800w; 0x0e79a800w; 0x7e79a800w; 0x2e79a800w; 0x5ef9a800w;
      0x0ef9a800w; 0x7ef9a800w; 0x2ef9a800w; 0x5ef9b800w; 0x0ef9b800w;
      0x7ef9b800w} ⇒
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
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    REFL_TAC,
    prepare_witness `0w:word128` >> normalize_witness >> eval_early >> enable_features >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    eval_fpsimd >> simplify_result >> eval_fpsimd >> simplify_result >>
    REFL_TAC
  ]
QED
