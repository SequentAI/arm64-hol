Theory aslCompleteFpsimdExtraNonVacuity2
Ancestors aslCompleteFpsimdWitness aslCompleteFpsimdRestPending intreal
Libs aslCompleteFpsimdWitnessLib

open aslCompleteFpsimdWitnessLib

Theorem asl_fpsimd_extra_2_witnesses_1:
  w ∈ {0x2e402400w; 0x7ec02400w} ⇒
  asl_fpsimd_three_extra_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  prepare_witness_set >> normalize_witness >> eval_early >> enable_features >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  REFL_TAC
QED

Theorem asl_fpsimd_extra_2_witnesses_2:
  w ∈ {0x2ec02400w; 0x0e401400w} ⇒
  asl_fpsimd_three_extra_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  prepare_witness_set >> normalize_witness >> eval_early >> enable_features >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  REFL_TAC
QED

Theorem asl_fpsimd_extra_2_witnesses_3:
  w ∈ {0x2e401400w; 0x2e40e400w} ⇒
  asl_fpsimd_three_extra_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  prepare_witness_set >> normalize_witness >> eval_early >> enable_features >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  REFL_TAC
QED

Theorem asl_fpsimd_extra_2_witnesses_4:
  w ∈ {0x2e40c400w; 0x2e403c00w} ⇒
  asl_fpsimd_three_extra_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  prepare_witness_set >> normalize_witness >> eval_early >> enable_features >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  REFL_TAC
QED

Theorem asl_fpsimd_extra_2_witnesses_5:
  w ∈ {0x0e403400w; 0x2e403400w} ⇒
  asl_fpsimd_three_extra_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  prepare_witness_set >> normalize_witness >> eval_early >> enable_features >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  REFL_TAC
QED

Theorem asl_fpsimd_extra_2_witnesses_6:
  w ∈ {0x0ec03400w; 0x2ec03400w} ⇒
  asl_fpsimd_three_extra_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  prepare_witness_set >> normalize_witness >> eval_early >> enable_features >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  witness_lane >> witness_lane >> witness_lane >> witness_lane >>
  REFL_TAC
QED
