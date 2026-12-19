Theory aslCompleteLoadStoreMopsWitness
Ancestors aslCompleteLoadStoreMops aslCompleteLoadStoreNonVacuity aslNonVacuity aslDecodeNonVacuity
          aslCompleteCommon
Libs aslEvalLib

Definition mops_witness_def:
  mops_witness w =
    memory_witness w with regstate updated_by
      (λrs. rs with bitvector_64_reg := rs.bitvector_64_reg⦇
         "SCR_EL3" ↦ 0x4000000001w;
         "SCTLR_EL1" ↦ 0x200000000w;
         "HCRX_EL2" ↦ 0x800w
       ⦈)
End

Triviality mops_witness_config:
  state_rel (memory_witness_state w) (mops_witness w) ∧ arm64_asl_full (mops_witness w) ∧
  SEE_ref.read_from (mops_witness w).regstate = -1 ∧
  ¬BranchTaken_ref.read_from (mops_witness w).regstate
Proof
  PURE_REWRITE_TAC [mops_witness_def] >>
  assume_tac (Q.INST [`w` |-> `w`] memory_witness_config) >>
  conj_tac >- fs[state_rel_def, gpr_rel_def, vreg_rel_def, flag_rel_def,
    armv9_typesTheory.PC_ref_def, armv9_typesTheory.SP_EL0_ref_def,
    armv9_typesTheory.PSTATE_ref_def, armv9_typesTheory.Z_ref_def,
    armv9_typesTheory.FPCR_ref_def, armv9_typesTheory.FPSR_ref_def,
    combinTheory.APPLY_UPDATE_THM] >>
  fs (aslEvalLib.rel_simps @ [armv9_typesTheory.SEE_ref_def,
       armv9_typesTheory.BranchTaken_ref_def,
       EVAL ``word_bit 0 (0x4000000001w:word64)``,
       EVAL ``word_bit 1 (0x200000000w:word64)``,
       EVAL ``word_bit 24 (0x200000000w:word64)``])
QED

Theorem mops_clamped_count_ne_min:
  ¬word_bit 63 (clamped:word64) ⇒
  (if negate_size then -clamped else clamped) ≠ 0x8000000000000000w
Proof
  Cases_on `negate_size` >> simp[] >> blastLib.BBLAST_TAC
QED

Triviality w2i_positive_64:
  0 < w2i (v:word64) ⇔ (0w:word64) < v
Proof
  simp[integer_wordTheory.WORD_LTi, integer_wordTheory.word_0_w2i]
QED

Theorem mops_prologue_stage_size_obstruction:
  (ARB:word64) = 0x8000000000000000w ∧
  (copy_size:word64) ≠ 0x8000000000000000w ⇒
  CPYPreSizeChoice toaddr fromaddr copy_size a = {(Value ARB,a)} ∧
  SETPreSizeChoice toaddr copy_size is_setg a = {(Value ARB,a)} ∧
  ¬((word_bit 63 (ARB:word64) = word_bit 63 copy_size ∨ (ARB:word64) = 0w) ∧
    (if 0 < w2i copy_size then w2i (ARB:word64) ≤ w2i copy_size
     else w2i copy_size ≤ w2i (ARB:word64)))
Proof
  strip_tac >>
  conj_tac >- EVAL_TAC >>
  conj_tac >- EVAL_TAC >>
  qpat_x_assum `copy_size ≠ _` mp_tac >>
  asm_simp_tac bool_ss [GSYM integer_wordTheory.WORD_LEi, w2i_positive_64] >>
  blastLib.BBLAST_TAC
QED

val profile = EVAL ``features_of asl_profile_v94``
val feature_list = lhs (concl profile)
val feature_index = listSyntax.mk_el
val profile_elements = List.tabulate (259, fn n =>
  let val idx = numSyntax.term_of_int n
  in TRANS (RAND_CONV (K profile) (feature_index (idx,feature_list)))
       (EVAL (feature_index (idx,rhs (concl profile)))) end)

val _ = aslEvalLib.exec_compset :=
  aslEvalLib.exec_cmp_with [] (computeLib.add_thms
    (witness_x64_def :: lemTheory.w2ui_def :: integer_wordTheory.word_0_w2i ::
     EVAL ``LENGTH (features_of asl_profile_v94)`` :: profile_elements))

val step = aslEvalLib.exec_step_tac (rand o lhs)

fun steps n = funpow n (fn tac => step >> tac) ALL_TAC

Triviality mops_prologue_values:
  w ∈ {0x1d020420w; 0x19020420w; 0x19c20420w} ∧ (ARB:word64) = 0w ∧ ¬(ARB:bool) ⇒
  IMAGE FST (asl_execute w (mops_witness w)) = {Value ()}
Proof
  strip_tac >>
  qpat_x_assum `w ∈ _` mp_tac >>
  simp_tac (srw_ss()) [] >> strip_tac >> gvs[] >>
  PURE_REWRITE_TAC [asl_execute_def, mops_witness_def, memory_witness_def, asl_witness_def,
                    witness_x64_def, witness_pstate_def, memory_witness_state_def, decode_witness_def] >|
  [
    steps 12 >> steps 12 >> steps 12 >> steps 12 >>
    asm_simp_tac (srw_ss()) [] >>
    steps 12 >> steps 12 >> steps 12 >> steps 12 >>
    simp[],
    steps 12 >> steps 12 >> steps 12 >> steps 12 >>
    asm_simp_tac (srw_ss()) [] >>
    steps 12 >> steps 12 >> steps 12 >> steps 12 >>
    simp[],
    steps 12 >> steps 12 >> steps 12 >> steps 12 >>
    asm_simp_tac (srw_ss()) [] >>
    steps 12 >> steps 12 >> steps 12 >> steps 12 >>
    simp[]
  ]
QED

Triviality mops_main_epilogue_values:
  w ∈ {0x1d420420w; 0x1d820420w; 0x19420420w; 0x19820420w; 0x19c24420w; 0x19c28420w} ∧ (ARB:word64) = 0w ∧ ¬(ARB:bool) ⇒
  IMAGE FST (asl_execute w (mops_witness w)) = {Value ()}
Proof
  strip_tac >>
  qpat_x_assum `w ∈ _` mp_tac >>
  simp_tac (srw_ss()) [] >> strip_tac >> gvs[] >>
  PURE_REWRITE_TAC [asl_execute_def, mops_witness_def, memory_witness_def, asl_witness_def,
                    witness_x64_def, witness_pstate_def, memory_witness_state_def, decode_witness_def] >|
  [
    steps 12 >> steps 12 >> steps 12 >> steps 12 >>
    asm_simp_tac (srw_ss()) [] >>
    steps 12 >> steps 12 >> steps 12 >> steps 12 >>
    simp[],
    steps 12 >> steps 12 >> steps 12 >> steps 12 >>
    asm_simp_tac (srw_ss()) [] >>
    steps 12 >> steps 12 >> steps 12 >> steps 12 >>
    simp[],
    steps 12 >> steps 12 >> steps 12 >> steps 12 >>
    asm_simp_tac (srw_ss()) [] >>
    steps 12 >> steps 12 >> steps 12 >> steps 12 >>
    simp[],
    steps 12 >> steps 12 >> steps 12 >> steps 12 >>
    asm_simp_tac (srw_ss()) [] >>
    steps 12 >> steps 12 >> steps 12 >> steps 12 >>
    simp[],
    steps 12 >> steps 12 >> steps 12 >> steps 12 >>
    asm_simp_tac (srw_ss()) [] >>
    steps 12 >> steps 12 >> steps 12 >> steps 12 >>
    simp[],
    steps 12 >> steps 12 >> steps 12 >> steps 12 >>
    asm_simp_tac (srw_ss()) [] >>
    steps 12 >> steps 12 >> steps 12 >> steps 12 >>
    simp[]
  ]
QED

Triviality mops_execution_witness:
  asl_load_store_mops_pending w ∧ Value () ∈ IMAGE FST (asl_execute w (mops_witness w)) ⇒
  asl_load_store_mops_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  strip_tac >> asm_simp_tac bool_ss [] >>
  qpat_x_assum `_ ∈ IMAGE FST _` mp_tac >>
  simp_tac bool_ss [pred_setTheory.IN_IMAGE, pairTheory.EXISTS_PROD, pairTheory.FST] >>
  strip_tac >> gvs[] >>
  rename1 `(Value (), result) ∈ asl_execute w (mops_witness w)` >>
  qexistsl_tac [`memory_witness_state w`, `mops_witness w`] >>
  `(memory_witness_state w).pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 (memory_witness_state w) (memory_witness_state w).pc` by EVAL_TAC >>
  `fetch functional_storage (memory_witness_state w) = w` by (EVAL_TAC >> blastLib.BBLAST_TAC) >>
  asm_simp_tac bool_ss [mops_witness_config] >>
  `3w && (memory_witness_state w).pc = 0w` by
    (ONCE_REWRITE_TAC [wordsTheory.WORD_AND_COMM] >> FIRST_ASSUM ACCEPT_TAC) >>
  asm_simp_tac bool_ss [] >>
  irule asl_execute_witness_step >>
  simp_tac bool_ss [mops_witness_config] >>
  qexistsl_tac [`memory_witness_state w`, `result`] >>
  asm_simp_tac bool_ss [mops_witness_config]
QED

Theorem asl_load_store_mops_prologue_witnesses:
  w ∈ {0x1d020420w; 0x19020420w; 0x19c20420w} ∧ (ARB:word64) = 0w ∧ ¬(ARB:bool) ⇒
  asl_load_store_mops_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  strip_tac >>
  irule mops_execution_witness >>
  conj_tac >- (qpat_x_assum `w ∈ _` mp_tac >> simp_tac (srw_ss()) [] >>
              strip_tac >> gvs[] >> EVAL_TAC) >>
  asm_simp_tac bool_ss [mops_prologue_values, pred_setTheory.IN_SING]
QED

Theorem asl_load_store_mops_main_epilogue_witnesses:
  w ∈ {0x1d420420w; 0x1d820420w; 0x19420420w; 0x19820420w; 0x19c24420w; 0x19c28420w} ∧ (ARB:word64) = 0w ∧ ¬(ARB:bool) ⇒
  asl_load_store_mops_pending w ∧
  ∃s a t.
    state_rel s a ∧ arm64_asl_full a ∧ s.pc && 3w = 0w ∧
    access_ok functional_storage Execute 4 s s.pc ∧
    fetch functional_storage s = w ∧
    (Value (),t) ∈ arm64_asl_next a
Proof
  strip_tac >>
  irule mops_execution_witness >>
  conj_tac >- (qpat_x_assum `w ∈ _` mp_tac >> simp_tac (srw_ss()) [] >>
              strip_tac >> gvs[] >> EVAL_TAC) >>
  asm_simp_tac bool_ss [mops_main_epilogue_values, pred_setTheory.IN_SING]
QED
