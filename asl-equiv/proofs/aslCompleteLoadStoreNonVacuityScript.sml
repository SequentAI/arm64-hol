Theory aslCompleteLoadStoreNonVacuity
Ancestors aslCompleteCommon aslCompleteLoadStoreDecode aslCompleteLoadStorePair aslStep
          aslCompleteLoadStoreSingle aslNonVacuity aslDecodeNonVacuity aslMemLemmas
Libs aslEvalLib aslMemLib wordsLib

Definition memory_witness_state_def:
  memory_witness_state w = (decode_witness w) with sp := 8w
End

Definition memory_witness_def:
  memory_witness w =
    asl_witness (features_of asl_profile_v94) (memory_witness_state w) with regstate updated_by
      (λrs. rs with <|
         bitvector_64_reg := rs.bitvector_64_reg⦇"TCR_EL1" ↦ 0x100010w⦈;
         bitvector_32_reg := rs.bitvector_32_reg⦇"__ThisInstr" ↦ w⦈;
         int_reg := rs.int_reg⦇"SEE" ↦ -1⦈
       |>)
End

Theorem memory_witness_config:
  state_rel (memory_witness_state w) (memory_witness w) ∧
  arm64_asl_full (memory_witness w) ∧
  SEE_ref.read_from (memory_witness w).regstate = -1 ∧
  ¬BranchTaken_ref.read_from (memory_witness w).regstate
Proof
  PURE_REWRITE_TAC [memory_witness_def] >>
  qabbrev_tac `a = asl_witness (features_of asl_profile_v94) (memory_witness_state w)` >>
  `state_rel (memory_witness_state w) a ∧ arm64_asl_config a ∧
   FeatureImpl_ref.read_from a.regstate = features_of asl_profile_v94` by
    simp[Abbr`a`, asl_witness_config] >>
  `a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
    ¬a.regstate.bool_reg "__BranchTaken"` by
    simp[Abbr`a`, asl_witness_def, witness_x64_def] >>
  conj_tac >- fs[state_rel_def, gpr_rel_def, vreg_rel_def, flag_rel_def,
    armv9_typesTheory.PC_ref_def, armv9_typesTheory.SP_EL0_ref_def,
    armv9_typesTheory.PSTATE_ref_def, armv9_typesTheory.Z_ref_def,
    combinTheory.APPLY_UPDATE_THM] >>
  fs (aslEvalLib.rel_simps @ [armv9_typesTheory.SEE_ref_def,
       armv9_typesTheory.BranchTaken_ref_def,
       EVAL ``word_bit 37 (0x100010w:word64)``,
       EVAL ``word_bit 38 (0x100010w:word64)``,
       EVAL ``word_bit 34 (0w:word64)``])
QED

Triviality asl_execute_of_decode_value:
  arm64_asl_config a ∧
  (Value (),t) ∈ DecodeA64 (w2ui (PC_ref.read_from a.regstate)) w a ⇒
  (Value (),t) ∈ asl_execute w a
Proof
  strip_tac >>
  rewrite_tac [asl_execute_def, armv9_p32Theory.DecodeExecute_def,
               armv9_p32Theory.TryDecodeExecute_def, sail2_concurrency_interfaceTheory.try_catch_def,
               sail2_state_monadTheory.try_catchS_def] >>
  simp[pred_setTheory.IN_BIGUNION_IMAGE] >>
  qexists_tac `(Value (),t)` >>
  simp[sail2_state_monadTheory.returnS_def, pairTheory.UNCURRY] >>
  qexists_tac `(Value (),t)` >>
  simp[sail2_state_monadTheory.returnS_def, pairTheory.UNCURRY, asl_execute_decode_config]
QED

Theorem memory_witness_step:
  word_bit 27 w ∧ ¬word_bit 25 w ∧
  Value () ∈ IMAGE FST
    (DecodeA64_LoadStore (w2ui (PC_ref.read_from (memory_witness w).regstate))
      w (memory_witness w)) ⇒
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  strip_tac >>
  `∃result. (Value (),result) ∈
    DecodeA64_LoadStore (w2ui (PC_ref.read_from (memory_witness w).regstate))
      w (memory_witness w)` by
    (qpat_x_assum `_ ∈ IMAGE FST _` mp_tac >>
     simp[pred_setTheory.IN_IMAGE, pairTheory.EXISTS_PROD]) >>
  qexistsl_tac [`memory_witness_state w`, `memory_witness w`] >>
  `(memory_witness_state w).pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 (memory_witness_state w) (memory_witness_state w).pc` by EVAL_TAC >>
  `fetch functional_storage (memory_witness_state w) = w` by
    (EVAL_TAC >> blastLib.BBLAST_TAC) >>
  asm_simp_tac bool_ss [memory_witness_config] >>
  irule asl_execute_witness_step >>
  simp_tac bool_ss [memory_witness_config] >>
  qexistsl_tac [`memory_witness_state w`, `result`] >>
  asm_simp_tac bool_ss [memory_witness_config] >>
  irule asl_execute_of_decode_value >>
  metis_tac[asl_dispatch_load_store, memory_witness_config, arm64_asl_full_def]
QED

val memory_step = aslMemLib.mem_step_tac false ALL_TAC (rand o lhs)

Triviality witness_pair_overlap:
  w ∈ {0x28c00400w; 0x29c00400w; 0x68c00400w; 0x69c00400w;
       0xa8c00400w; 0xa9c00400w; 0xa8800400w; 0xa9800400w} ∧
  arm64_asl_full a ∧ state_rel s a ∧
  a.regstate.int_reg "SEE" = -1 ∧
  a.regstate.bitvector_64_reg "R0" = 0w ∧
  a.regstate.bitvector_64_reg "TCR_EL1" = 0x100010w ⇒
  IMAGE FST (DecodeA64_LoadStore (w2ui (PC_ref.read_from a.regstate)) w a) =
    {Value ()}
Proof
  strip_tac >>
  qpat_x_assum `w ∈ _` mp_tac >>
  simp_tac (srw_ss()) [] >> strip_tac >> gvs[] >|
  [
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    simp[],
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    simp[],
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    simp[],
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    simp[],
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    simp[],
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    simp[],
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    simp[],
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    simp[]
  ]
QED

Theorem memory_witness_regs:
  (memory_witness w).regstate.int_reg "SEE" = -1 ∧
  (memory_witness w).regstate.bitvector_64_reg "R0" = 0w ∧
  (memory_witness w).regstate.bitvector_64_reg "TCR_EL1" = 0x100010w ∧
  (memory_witness w).regstate.bitvector_64_reg "SCTLR_EL1" = 0w ∧
  (memory_witness w).regstate.bitvector_64_reg "SP_EL0" = 8w
Proof
  simp[memory_witness_def, asl_witness_def, witness_x64_def, memory_witness_state_def, decode_witness_def,
       combinTheory.APPLY_UPDATE_THM]
QED

Theorem aligned_memory_witness_step:
  word_bit 27 w ∧ ¬word_bit 25 w ∧
  (∀a s. arm64_asl_full a ∧ state_rel s a ∧
     a.regstate.int_reg "SEE" = -1 ∧ a.regstate.bitvector_64_reg "R0" = 0w ∧
     a.regstate.bitvector_64_reg "HCR_EL2" = 0w ∧
     a.regstate.bitvector_64_reg "TCR_EL1" = 0x100010w ∧
     a.regstate.bitvector_64_reg "SCTLR_EL1" = 0w ∧
     a.regstate.bitvector_64_reg "SP_EL0" = 8w ⇒
     IMAGE FST (DecodeA64_LoadStore (w2ui (PC_ref.read_from a.regstate)) w a) = {Value ()}) ⇒
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  strip_tac >>
  irule memory_witness_step >> asm_simp_tac bool_ss [] >>
  `(memory_witness w).regstate.bitvector_64_reg "HCR_EL2" = 0w` by
    simp[memory_witness_def, asl_witness_def, witness_x64_def, combinTheory.APPLY_UPDATE_THM] >>
  first_x_assum (qspecl_then [`memory_witness w`, `memory_witness_state w`] mp_tac) >>
  asm_simp_tac bool_ss [memory_witness_regs, memory_witness_config] >>
  strip_tac >> asm_simp_tac bool_ss [pred_setTheory.IN_SING]
QED

Theorem asl_load_store_pair_witnesses:
  w ∈ {0x28c00400w; 0x29c00400w; 0x68c00400w; 0x69c00400w;
       0xa8c00400w; 0xa9c00400w; 0xa8800400w; 0xa9800400w} ⇒
  asl_load_store_pair_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  strip_tac >>
  `word_bit 27 w ∧ ¬word_bit 25 w ∧ asl_load_store_pair_pending w` by
    (pop_assum mp_tac >> simp_tac (srw_ss()) [asl_load_store_pair_pending_def] >>
     strip_tac >> gvs[] >> EVAL_TAC) >>
  `IMAGE FST
    (DecodeA64_LoadStore (w2ui (PC_ref.read_from (memory_witness w).regstate))
       w (memory_witness w)) = {Value ()}` by
    metis_tac[witness_pair_overlap, memory_witness_config, memory_witness_regs] >>
  `Value () ∈ IMAGE FST
    (DecodeA64_LoadStore (w2ui (PC_ref.read_from (memory_witness w).regstate))
       w (memory_witness w))` by asm_rewrite_tac[pred_setTheory.IN_SING] >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  irule memory_witness_step >> asm_rewrite_tac[]
QED

Triviality witness_single_overlap:
  w ∈ {0xb8400400w; 0xb8400c00w; 0xb8000400w; 0xb8000c00w} ∧
  arm64_asl_full a ∧ state_rel s a ∧
  a.regstate.int_reg "SEE" = -1 ∧
  a.regstate.bitvector_64_reg "R0" = 0w ∧
  a.regstate.bitvector_64_reg "TCR_EL1" = 0x100010w ⇒
  IMAGE FST (DecodeA64_LoadStore (w2ui (PC_ref.read_from a.regstate)) w a) =
    {Value ()}
Proof
  strip_tac >>
  qpat_x_assum `w ∈ _` mp_tac >>
  simp_tac (srw_ss()) [] >> strip_tac >> gvs[] >|
  [
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    simp[],
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    simp[],
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    simp[],
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    memory_step >> memory_step >> memory_step >> memory_step >>
    simp[]
  ]
QED

Theorem asl_load_store_single_witnesses:
  w ∈ {0xb8400400w; 0xb8400c00w; 0xb8000400w; 0xb8000c00w} ⇒
  asl_load_store_single_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  strip_tac >>
  `word_bit 27 w ∧ ¬word_bit 25 w ∧ asl_load_store_single_pending w` by
    (pop_assum mp_tac >> simp_tac (srw_ss()) [asl_load_store_single_pending_def] >>
     strip_tac >> gvs[] >> EVAL_TAC) >>
  `IMAGE FST
    (DecodeA64_LoadStore (w2ui (PC_ref.read_from (memory_witness w).regstate))
       w (memory_witness w)) = {Value ()}` by
    metis_tac[witness_single_overlap, memory_witness_config, memory_witness_regs] >>
  `Value () ∈ IMAGE FST
    (DecodeA64_LoadStore (w2ui (PC_ref.read_from (memory_witness w).regstate))
       w (memory_witness w))` by asm_rewrite_tac[pred_setTheory.IN_SING] >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  irule memory_witness_step >> asm_rewrite_tac[]
QED
