Theory aslCompleteFpsimdScalarUnaryNonVacuity
Ancestors aslCompleteFpsimdWitness aslCompleteFpsimdScalarPending intreal
Libs aslCompleteFpsimdWitnessLib

open aslCompleteFpsimdWitnessLib

Theorem asl_fpsimd_scalar_unary_witnesses_1:
  w ∈ {0x1e634000w; 0x1e20c000w} ⇒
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

Theorem asl_fpsimd_scalar_unary_witnesses_2:
  w ∈ {0x1e204000w; 0x1e214000w} ⇒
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

Theorem asl_fpsimd_scalar_unary_witnesses_3:
  w ∈ {0x1e21c000w; 0x1e624000w} ⇒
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

Theorem asl_fpsimd_scalar_unary_witnesses_4:
  w ∈ {0x1e264000w; 0x1e27c000w} ⇒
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

Theorem asl_fpsimd_scalar_unary_witnesses_5:
  w ∈ {0x1e254000w; 0x1e244000w} ⇒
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

Theorem asl_fpsimd_scalar_unary_witnesses_6:
  w ∈ {0x1e24c000w; 0x1e274000w} ⇒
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

Theorem asl_fpsimd_scalar_unary_witnesses_7:
  w ∈ {0x1e25c000w} ⇒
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
