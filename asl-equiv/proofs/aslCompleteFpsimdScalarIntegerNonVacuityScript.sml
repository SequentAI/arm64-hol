Theory aslCompleteFpsimdScalarIntegerNonVacuity
Ancestors aslCompleteFpsimdWitness aslCompleteFpsimdScalarPending intreal
Libs aslCompleteFpsimdWitnessLib

open aslCompleteFpsimdWitnessLib

Theorem asl_fpsimd_scalar_integer_witnesses_1:
  w ∈ {0x1e240000w; 0x1e250000w; 0x1e300000w} ⇒
  asl_fpsimd_scalar_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  prepare_witness_set >> normalize_witness >> eval_early >> enable_features >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  witness_step >> witness_step >>
  REFL_TAC
QED

Theorem asl_fpsimd_scalar_integer_witnesses_2:
  w ∈ {0x1e310000w; 0x1e200000w; 0x1e210000w} ⇒
  asl_fpsimd_scalar_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  prepare_witness_set >> normalize_witness >> eval_early >> enable_features >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  witness_step >> witness_step >>
  REFL_TAC
QED

Theorem asl_fpsimd_scalar_integer_witnesses_3:
  w ∈ {0x1e280000w; 0x1e290000w; 0x1e380000w} ⇒
  asl_fpsimd_scalar_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  prepare_witness_set >> normalize_witness >> eval_early >> enable_features >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  witness_step >> witness_step >>
  REFL_TAC
QED

Theorem asl_fpsimd_scalar_integer_witnesses_4:
  w ∈ {0x1e390000w; 0x1e7e0000w; 0x1e220000w} ⇒
  asl_fpsimd_scalar_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  prepare_witness_set >> normalize_witness >> eval_early >> enable_features >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  witness_step >> witness_step >>
  REFL_TAC
QED

Theorem asl_fpsimd_scalar_integer_witnesses_5:
  w ∈ {0x1e230000w} ⇒
  asl_fpsimd_scalar_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  prepare_witness_set >> normalize_witness >> eval_early >> enable_features >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  witness_step >> witness_step >> witness_step >> witness_step >>
  witness_step >> witness_step >>
  REFL_TAC
QED
