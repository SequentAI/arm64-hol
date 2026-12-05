Theory aslCompleteLoadStoreExclusiveWitness
Ancestors aslCompleteLoadStoreNonVacuity aslCompleteLoadStoreExclusive aslNonVacuity aslDecodeNonVacuity
Libs aslCompleteLoadStoreWitnessLib

open aslCompleteLoadStoreWitnessLib

Triviality ordered_gpr_value:
  w ∈ {0xc8df7c01w; 0xc8dffc01w; 0xc89f7c01w; 0xc89ffc01w} ∧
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
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    simp[]
  ]
QED

Theorem asl_load_store_ordered_gpr_witnesses:
  w ∈ {0xc8df7c01w; 0xc8dffc01w; 0xc89f7c01w; 0xc89ffc01w} ⇒
  asl_load_store_exclusive_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  strip_tac >>
  `word_bit 27 w ∧ ¬word_bit 25 w ∧ asl_load_store_exclusive_pending w` by
    (pop_assum mp_tac >> simp_tac (srw_ss()) [] >> strip_tac >> gvs[] >> EVAL_TAC) >>
  conj_tac >- asm_rewrite_tac [] >>
  irule aligned_memory_witness_step >>
  metis_tac[ordered_gpr_value]
QED

Triviality exclusive_single_value:
  w ∈ {0xc85f7c01w; 0xc8027c01w} ∧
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
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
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
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    simp[]
  ]
QED

Theorem asl_load_store_exclusive_single_witnesses:
  w ∈ {0xc85f7c01w; 0xc8027c01w} ⇒
  asl_load_store_exclusive_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  strip_tac >>
  `word_bit 27 w ∧ ¬word_bit 25 w ∧ asl_load_store_exclusive_pending w` by
    (pop_assum mp_tac >> simp_tac (srw_ss()) [] >> strip_tac >> gvs[] >> EVAL_TAC) >>
  conj_tac >- asm_rewrite_tac [] >>
  irule aligned_memory_witness_step >>
  metis_tac[exclusive_single_value]
QED

Triviality exclusive_pair_value:
  w ∈ {0x887f0c01w; 0x88220c01w} ∧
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
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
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
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    simp[]
  ]
QED

Theorem asl_load_store_exclusive_pair_witnesses:
  w ∈ {0x887f0c01w; 0x88220c01w} ⇒
  asl_load_store_exclusive_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  strip_tac >>
  `word_bit 27 w ∧ ¬word_bit 25 w ∧ asl_load_store_exclusive_pending w` by
    (pop_assum mp_tac >> simp_tac (srw_ss()) [] >> strip_tac >> gvs[] >> EVAL_TAC) >>
  conj_tac >- asm_rewrite_tac [] >>
  irule aligned_memory_witness_step >>
  metis_tac[exclusive_pair_value]
QED

val v2w_tm = ``v2w``

fun split_compare (asms,g) =
  let
    val known = free_varsl (g :: asms)
    fun is_compare t =
      is_eq t andalso type_of (lhs t) = ``:word64`` andalso
      can (find_term (same_const v2w_tm)) t andalso
      List.all (fn v => tmem v known) (free_vars t)
    val condition = find_term is_compare g
  in ASM_CASES_TAC condition (asms,g) end

Triviality cas_value:
  w ∈ {0xc8a27c01w; 0x08227c04w} ∧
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
    fs[] >>
    ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
    fs[] >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    split_compare >> asm_rewrite_tac [] >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    simp[],
    ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
    ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
    fs[] >>
    ordinary_step >> ordinary_step >> ordinary_step >> ordinary_step >>
    fs[] >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    split_compare >> asm_rewrite_tac [] >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    simp[]
  ]
QED

Theorem asl_load_store_cas_witnesses:
  w ∈ {0xc8a27c01w; 0x08227c04w} ⇒
  asl_load_store_exclusive_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  strip_tac >>
  `word_bit 27 w ∧ ¬word_bit 25 w ∧ asl_load_store_exclusive_pending w` by
    (pop_assum mp_tac >> simp_tac (srw_ss()) [] >> strip_tac >> gvs[] >> EVAL_TAC) >>
  conj_tac >- asm_rewrite_tac [] >>
  irule aligned_memory_witness_step >>
  metis_tac[cas_value]
QED
