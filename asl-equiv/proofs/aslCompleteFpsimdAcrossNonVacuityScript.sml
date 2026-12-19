Theory aslCompleteFpsimdAcrossNonVacuity
Ancestors aslCompleteFpsimdWitness aslCompleteFpsimdPending intreal
Libs aslCompleteFpsimdWitnessLib

open aslCompleteFpsimdWitnessLib

val eval_before_reduce = eval_lanes_with [``armv9_p25$Reduce__1``] []

Theorem asl_fpsimd_reduce_fp_witnesses:
  w ∈ {0x7e30d800w; 0x7e30c800w; 0x7eb0c800w; 0x6e30c800w; 0x6eb0c800w;
      0x7e30f800w; 0x7eb0f800w; 0x6e30f800w; 0x6eb0f800w} ⇒
  asl_fpsimd_reduce_fp_pending w ∧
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
    eval_before_reduce >> simplify_result >>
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
    eval_before_reduce >> simplify_result >>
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
    eval_before_reduce >> simplify_result >>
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
    eval_before_reduce >> simplify_result >>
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
    eval_before_reduce >> simplify_result >>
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
    eval_before_reduce >> simplify_result >>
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
    eval_before_reduce >> simplify_result >>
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
    eval_before_reduce >> simplify_result >>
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
