Theory aslCompleteFpsimdThreeSameNonVacuity1
Ancestors aslCompleteFpsimdWitness aslCompleteFpsimdPending intreal
Libs aslCompleteFpsimdWitnessLib

open aslCompleteFpsimdWitnessLib

Theorem asl_fpsimd_three_same_fp_witnesses_1:
  w ∈ {0x7ea0d400w; 0x2ea0d400w; 0x7e20ec00w; 0x2e20ec00w; 0x7ea0ec00w;
      0x2ea0ec00w; 0x5e20e400w; 0x0e20e400w; 0x7e20e400w; 0x2e20e400w;
      0x7ea0e400w; 0x2ea0e400w; 0x0e20d400w; 0x2e20d400w; 0x2e20fc00w;
      0x0e20f400w} ⇒
  asl_fpsimd_three_same_fp_pending w ∧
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
