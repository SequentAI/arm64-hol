Theory aslCompleteFpsimdExtraNonVacuity1
Ancestors aslCompleteFpsimdBFloat aslCompleteFpsimdWitness aslCompleteFpsimdRestPending intreal
Libs aslCompleteFpsimdWitnessLib

open aslCompleteFpsimdWitnessLib

val bfloat_lane =
  eval_lanes_with [``BFDotAdd``] [asl_fpsimd_bfdot_zero] >> simplify_result

Theorem asl_fpsimd_extra_1_witnesses_1:
  w ∈ {0x2e40fc00w} ⇒
  asl_fpsimd_three_extra_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  prepare_witness_set >> normalize_witness >> eval_early >> enable_features >>
  bfloat_lane >> bfloat_lane >> bfloat_lane >> bfloat_lane >>
  bfloat_lane >> bfloat_lane >> bfloat_lane >> bfloat_lane >>
  bfloat_lane >> bfloat_lane >> bfloat_lane >> bfloat_lane >>
  bfloat_lane >> bfloat_lane >> bfloat_lane >> bfloat_lane >>
  bfloat_lane >> bfloat_lane >> bfloat_lane >> bfloat_lane >>
  REFL_TAC
QED

Theorem asl_fpsimd_bfmlal_vector_witness:
  w ∈ {0x2ec0fc00w} ⇒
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

Theorem asl_fpsimd_bfmmla_witness:
  w = 0x6e40ec00w ⇒
  asl_fpsimd_three_extra_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  prepare_witness_set >> normalize_witness >> eval_early >> enable_features >>
  bfloat_lane >> bfloat_lane >> bfloat_lane >> bfloat_lane >>
  bfloat_lane >> bfloat_lane >> bfloat_lane >> bfloat_lane >>
  bfloat_lane >> bfloat_lane >> bfloat_lane >> bfloat_lane >>
  bfloat_lane >> bfloat_lane >> bfloat_lane >> bfloat_lane >>
  bfloat_lane >> bfloat_lane >> bfloat_lane >> bfloat_lane >>
  bfloat_lane >> bfloat_lane >> bfloat_lane >> bfloat_lane >>
  bfloat_lane >> bfloat_lane >> bfloat_lane >> bfloat_lane >>
  bfloat_lane >> bfloat_lane >> bfloat_lane >> bfloat_lane >>
  bfloat_lane >> bfloat_lane >> bfloat_lane >> bfloat_lane >>
  bfloat_lane >> bfloat_lane >> bfloat_lane >> bfloat_lane >>
  bfloat_lane >> bfloat_lane >> bfloat_lane >> bfloat_lane >>
  bfloat_lane >> bfloat_lane >> bfloat_lane >> bfloat_lane >>
  bfloat_lane >> bfloat_lane >> bfloat_lane >> bfloat_lane >>
  REFL_TAC
QED

Theorem asl_fpsimd_extra_1_witnesses_2:
  w ∈ {0x7ec01400w} ⇒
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

Theorem asl_fpsimd_extra_1_witnesses_3:
  w ∈ {0x2ec01400w; 0x7e402c00w} ⇒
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

Theorem asl_fpsimd_extra_1_witnesses_4:
  w ∈ {0x2e402c00w; 0x7ec02c00w} ⇒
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

Theorem asl_fpsimd_extra_1_witnesses_5:
  w ∈ {0x2ec02c00w; 0x5e402400w} ⇒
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

Theorem asl_fpsimd_extra_1_witnesses_6:
  w ∈ {0x0e402400w; 0x7e402400w} ⇒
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
