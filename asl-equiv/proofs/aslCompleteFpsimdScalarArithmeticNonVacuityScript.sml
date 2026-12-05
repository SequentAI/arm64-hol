Theory aslCompleteFpsimdScalarArithmeticNonVacuity
Ancestors aslCompleteFpsimdWitness aslCompleteFpsimdScalarPending intreal
Libs aslCompleteFpsimdWitnessLib

open aslCompleteFpsimdWitnessLib

Theorem asl_fpsimd_scalar_arithmetic_witnesses_1:
  w ∈ {0x1e202800w} ⇒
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

Theorem asl_fpsimd_scalar_arithmetic_witnesses_2:
  w ∈ {0x1e203800w} ⇒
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

Theorem asl_fpsimd_scalar_arithmetic_witnesses_3:
  w ∈ {0x1e201800w} ⇒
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

Theorem asl_fpsimd_scalar_arithmetic_witnesses_4:
  w ∈ {0x1f000000w} ⇒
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

Theorem asl_fpsimd_scalar_arithmetic_witnesses_5:
  w ∈ {0x1f008000w} ⇒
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

Theorem asl_fpsimd_scalar_arithmetic_witnesses_6:
  w ∈ {0x1f200000w} ⇒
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

Theorem asl_fpsimd_scalar_arithmetic_witnesses_7:
  w ∈ {0x1f208000w} ⇒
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

Theorem asl_fpsimd_scalar_arithmetic_witnesses_8:
  w ∈ {0x1e204800w} ⇒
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

Theorem asl_fpsimd_scalar_arithmetic_witnesses_9:
  w ∈ {0x1e206800w} ⇒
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

Theorem asl_fpsimd_scalar_arithmetic_witnesses_10:
  w ∈ {0x1e205800w} ⇒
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

Theorem asl_fpsimd_scalar_arithmetic_witnesses_11:
  w ∈ {0x1e207800w} ⇒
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

Theorem asl_fpsimd_scalar_arithmetic_witnesses_12:
  w ∈ {0x1e200800w} ⇒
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

Theorem asl_fpsimd_scalar_arithmetic_witnesses_13:
  w ∈ {0x1e208800w} ⇒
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
