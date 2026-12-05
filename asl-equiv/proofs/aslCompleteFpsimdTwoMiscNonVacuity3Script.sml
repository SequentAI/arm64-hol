Theory aslCompleteFpsimdTwoMiscNonVacuity3
Ancestors aslCompleteFpsimdWitness aslCompleteFpsimdPending intreal
Libs aslCompleteFpsimdWitnessLib

open aslCompleteFpsimdWitnessLib

Theorem asl_fpsimd_two_misc_fp_witnesses_3:
  w ∈ {0x2ea1b800w; 0x0e216800w; 0x7e616800w; 0x2e616800w; 0x5ea1d800w;
      0x0ea1d800w; 0x5ea1f800w; 0x2e21e800w; 0x0e21e800w; 0x2e21f800w;
      0x0e21f800w; 0x2e218800w; 0x2ea19800w; 0x0e219800w; 0x0e218800w;
      0x0ea18800w} ⇒
  asl_fpsimd_two_misc_fp_pending w ∧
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
