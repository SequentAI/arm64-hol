Theory aslCompleteFpsimdFp16NonVacuity3
Ancestors aslCompleteFpsimdWitness aslCompleteFpsimdPending intreal
Libs aslCompleteFpsimdWitnessLib

open aslCompleteFpsimdWitnessLib

val eval_before_reduce = eval_lanes_with [``armv9_p25$Reduce__1``] []

Theorem asl_fpsimd_fp16_witnesses_3:
  w ∈ {0x2ef9b800w; 0x5e30c800w; 0x5eb0c800w; 0x0e30c800w; 0x0eb0c800w;
      0x5e30f800w; 0x5eb0f800w; 0x0e30f800w; 0x0eb0f800w; 0x5ef9d800w;
      0x0ef9d800w; 0x5ef9f800w; 0x2e798800w; 0x2ef99800w; 0x0e799800w;
      0x0e798800w} ⇒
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
    eval_before_reduce >> simplify_result >>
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
    eval_before_reduce >> simplify_result >>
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
    eval_before_reduce >> simplify_result >>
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
    eval_before_reduce >> simplify_result >>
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
    eval_before_reduce >> simplify_result >>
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
    eval_before_reduce >> simplify_result >>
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
    eval_before_reduce >> simplify_result >>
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
    eval_before_reduce >> simplify_result >>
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
    eval_before_reduce >> simplify_result >>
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
    eval_before_reduce >> simplify_result >>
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
    eval_before_reduce >> simplify_result >>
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
    eval_before_reduce >> simplify_result >>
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
    eval_before_reduce >> simplify_result >>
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
    eval_before_reduce >> simplify_result >>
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
    eval_before_reduce >> simplify_result >>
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
    eval_before_reduce >> simplify_result >>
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
