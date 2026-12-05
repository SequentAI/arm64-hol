Theory aslCompleteFpsimdFixedNonVacuity
Ancestors aslCompleteFpsimdWitness aslCompleteFpsimdRestPending intreal
Libs aslCompleteFpsimdWitnessLib

open aslCompleteFpsimdWitnessLib

Theorem asl_fpsimd_fixed_witnesses_1:
  w ∈ {0x5f20fc00w} ⇒
  asl_fpsimd_immediate_fp_pending w ∧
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
  witness_lane >> witness_lane >>
  REFL_TAC
QED

Theorem asl_fpsimd_fixed_witnesses_2:
  w ∈ {0x0f20fc00w} ⇒
  asl_fpsimd_immediate_fp_pending w ∧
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
  witness_lane >> witness_lane >>
  REFL_TAC
QED

Theorem asl_fpsimd_fixed_witnesses_3:
  w ∈ {0x7f20fc00w} ⇒
  asl_fpsimd_immediate_fp_pending w ∧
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
  witness_lane >> witness_lane >>
  REFL_TAC
QED

Theorem asl_fpsimd_fixed_witnesses_4:
  w ∈ {0x2f20fc00w} ⇒
  asl_fpsimd_immediate_fp_pending w ∧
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
  witness_lane >> witness_lane >>
  REFL_TAC
QED

Theorem asl_fpsimd_fixed_witnesses_5:
  w ∈ {0x5f20e400w} ⇒
  asl_fpsimd_immediate_fp_pending w ∧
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
  witness_lane >> witness_lane >>
  REFL_TAC
QED

Theorem asl_fpsimd_fixed_witnesses_6:
  w ∈ {0x0f20e400w} ⇒
  asl_fpsimd_immediate_fp_pending w ∧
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
  witness_lane >> witness_lane >>
  REFL_TAC
QED

Theorem asl_fpsimd_fixed_witnesses_7:
  w ∈ {0x7f20e400w} ⇒
  asl_fpsimd_immediate_fp_pending w ∧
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
  witness_lane >> witness_lane >>
  REFL_TAC
QED

Theorem asl_fpsimd_fixed_witnesses_8:
  w ∈ {0x2f20e400w} ⇒
  asl_fpsimd_immediate_fp_pending w ∧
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
  witness_lane >> witness_lane >>
  REFL_TAC
QED
