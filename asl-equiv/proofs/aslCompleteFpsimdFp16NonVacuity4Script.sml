Theory aslCompleteFpsimdFp16NonVacuity4
Ancestors aslCompleteFpsimdWitness aslCompleteFpsimdPending intreal
Libs aslCompleteFpsimdWitnessLib

open aslCompleteFpsimdWitnessLib

Theorem asl_fpsimd_fp16_witnesses_4:
  w ∈ {0x0ef98800w; 0x2e799800w; 0x0ef99800w; 0x7ef9d800w; 0x2ef9d800w;
      0x2ef9f800w; 0x5e79d800w; 0x0e79d800w; 0x7e79d800w; 0x2e79d800w} ⇒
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
    REFL_TAC
  ]
QED
