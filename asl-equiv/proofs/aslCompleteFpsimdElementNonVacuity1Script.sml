Theory aslCompleteFpsimdElementNonVacuity1
Ancestors aslCompleteFpsimdBFloat aslCompleteFpsimdWitness aslCompleteFpsimdRestPending intreal
Libs aslCompleteFpsimdWitnessLib

open aslCompleteFpsimdWitnessLib

val bfloat_lane =
  eval_lanes_with [``BFDotAdd``] [asl_fpsimd_bfdot_zero] >> simplify_result

Theorem asl_fpsimd_element_1_witnesses_1:
  w ∈ {0x0f40f000w} ⇒
  asl_fpsimd_element_fp_pending w ∧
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
  bfloat_lane >> bfloat_lane >>
  REFL_TAC
QED

Theorem asl_fpsimd_element_bfmlal_element_witness:
  w ∈ {0x0fc0f000w} ⇒
  asl_fpsimd_element_fp_pending w ∧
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
  bfloat_lane >> bfloat_lane >>
  REFL_TAC
QED

Theorem asl_fpsimd_element_1_witnesses_2:
  w ∈ {0x2f401000w; 0x5f001000w} ⇒
  asl_fpsimd_element_fp_pending w ∧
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
  witness_lane >> witness_lane >>
  REFL_TAC
QED

Theorem asl_fpsimd_element_1_witnesses_3:
  w ∈ {0x5f801000w; 0x0f001000w} ⇒
  asl_fpsimd_element_fp_pending w ∧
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
  witness_lane >> witness_lane >>
  REFL_TAC
QED

Theorem asl_fpsimd_element_1_witnesses_4:
  w ∈ {0x0f801000w; 0x5f005000w} ⇒
  asl_fpsimd_element_fp_pending w ∧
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
  witness_lane >> witness_lane >>
  REFL_TAC
QED

Theorem asl_fpsimd_element_1_witnesses_5:
  w ∈ {0x5f805000w} ⇒
  asl_fpsimd_element_fp_pending w ∧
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
  witness_lane >> witness_lane >>
  REFL_TAC
QED
