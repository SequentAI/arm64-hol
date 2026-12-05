Theory aslCompleteLoadStoreOrderedWitness
Ancestors aslCompleteLoadStoreNonVacuity aslCompleteLoadStoreOrdered aslNonVacuity aslDecodeNonVacuity
Libs aslCompleteLoadStoreWitnessLib

open aslCompleteLoadStoreWitnessLib

Triviality ordered_lane_load_value:
  arm64_asl_full a ∧ state_rel s a ∧
  a.regstate.int_reg "SEE" = -1 ∧
  a.regstate.bitvector_64_reg "R0" = 0w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
  a.regstate.bitvector_64_reg "TCR_EL1" = 0x100010w ⇒
  IMAGE FST (DecodeA64_LoadStore (w2ui (PC_ref.read_from a.regstate)) 0x0d418401w a) =
    {Value ()}
Proof
  strip_tac >>
  ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
  ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
  ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
  ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
  simp[] >>
  execute_step >> execute_step >> execute_step >> execute_step >>
  execute_step >> execute_step >> execute_step >> execute_step >>
  execute_step >> execute_step >> execute_step >> execute_step >>
  execute_step >> execute_step >> execute_step >> execute_step >>
  execute_step >> execute_step >> execute_step >> execute_step >>
  execute_step >> execute_step >> execute_step >> execute_step >>
  Cases_on `ARB:bool` >> asm_rewrite_tac [] >|
  [
    ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
    ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
    ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
    simp[],
    ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
    ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
    ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
    simp[]
  ]
QED

Theorem asl_load_store_ordered_lane_load_witness:
  asl_load_store_ordered_pending 0x0d418401w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = 0x0d418401w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  conj_tac >- EVAL_TAC >>
  irule aligned_memory_witness_step >>
  simp_tac bool_ss [EVAL ``word_bit 27 (0x0d418401w:word32)``, EVAL ``word_bit 25 (0x0d418401w:word32)``] >>
  metis_tac[ordered_lane_load_value]
QED

Triviality ordered_lane_store_value:
  arm64_asl_full a ∧ state_rel s a ∧
  a.regstate.int_reg "SEE" = -1 ∧
  a.regstate.bitvector_64_reg "R0" = 0w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
  a.regstate.bitvector_64_reg "TCR_EL1" = 0x100010w ⇒
  IMAGE FST (DecodeA64_LoadStore (w2ui (PC_ref.read_from a.regstate)) 0x0d018401w a) =
    {Value ()}
Proof
  strip_tac >>
  ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
  ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
  ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
  ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
  simp[] >>
  execute_step >> execute_step >> execute_step >> execute_step >>
  execute_step >> execute_step >> execute_step >> execute_step >>
  execute_step >> execute_step >> execute_step >> execute_step >>
  execute_step >> execute_step >> execute_step >> execute_step >>
  simp[]
QED

Theorem asl_load_store_ordered_lane_store_witness:
  asl_load_store_ordered_pending 0x0d018401w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = 0x0d018401w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  conj_tac >- EVAL_TAC >>
  irule aligned_memory_witness_step >>
  simp_tac bool_ss [EVAL ``word_bit 27 (0x0d018401w:word32)``, EVAL ``word_bit 25 (0x0d018401w:word32)``] >>
  metis_tac[ordered_lane_store_value]
QED

Triviality ordered_unscaled_value:
  w ∈ {0xd9400001w; 0xd9000001w} ∧
  arm64_asl_full a ∧ state_rel s a ∧
  a.regstate.int_reg "SEE" = -1 ∧ a.regstate.bitvector_64_reg "R0" = 0w ∧
  a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
  a.regstate.bitvector_64_reg "TCR_EL1" = 0x100010w ⇒
  IMAGE FST (DecodeA64_LoadStore (w2ui (PC_ref.read_from a.regstate)) w a) = {Value ()}
Proof
  strip_tac >>
  qpat_x_assum `w ∈ _` mp_tac >>
  simp_tac (srw_ss()) [] >> strip_tac >> gvs[] >|
  [
    ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
    ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
    ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
    ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
    simp[] >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    simp[],
    ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
    ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
    ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
    ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
    simp[] >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    simp[]
  ]
QED

Theorem asl_load_store_ordered_unscaled_witnesses:
  w ∈ {0xd9400001w; 0xd9000001w} ⇒
  asl_load_store_ordered_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  strip_tac >>
  `word_bit 27 w ∧ ¬word_bit 25 w ∧ asl_load_store_ordered_pending w` by
    (pop_assum mp_tac >> simp_tac (srw_ss()) [] >> strip_tac >> gvs[] >> EVAL_TAC) >>
  conj_tac >- asm_rewrite_tac [] >>
  irule aligned_memory_witness_step >>
  metis_tac[ordered_unscaled_value]
QED
