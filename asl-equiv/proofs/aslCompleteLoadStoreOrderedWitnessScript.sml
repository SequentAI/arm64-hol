Theory aslCompleteLoadStoreOrderedWitness
Ancestors aslCompleteLoadStoreNonVacuity aslCompleteLoadStoreOrdered aslMemLemmas
          aslNonVacuity aslDecodeNonVacuity
Libs aslEvalLib aslMemLib wordsLib

Triviality ordered_read_8:
  arm64_asl_full a ∧ (a:regstate sequential_state).memstate = asl_mem s.mem ∧
  plain_acc (acc with <|AccessDescriptor_acqpc := F; AccessDescriptor_acqsc := F|>) ⇒
  Mem_read 0w 8 acc a =
    {(Value (w2w (read_bytes functional_storage 8 s 0w) : word64), a)}
Proof
  simp_tac std_ss [plain_acc_def] >> strip_tac >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  simp[numLib.SUC_RULE arm64IsaTheory.read_bytes_def,
       arm64IsaTheory.functional_storage_def, integer_wordTheory.i2w_pos] >>
  blastLib.BBLAST_TAC
QED

val store_step = aslEvalLib.exec_step_tac (lhs o snd o dest_exists)

val write_byte_at_zero =
  map (fn a => SIMP_RULE (srw_ss()) [bitU_cond_eq] (INST [``a:word64`` |-> a] asl_mem_update))
      [``0w:word64``, ``1w:word64``, ``2w:word64``, ``3w:word64``,
       ``4w:word64``, ``5w:word64``, ``6w:word64``, ``7w:word64``]

Triviality ordered_set_8:
  arm64_asl_full a ∧ (a:regstate sequential_state).memstate = asl_mem s.mem ∧
  plain_acc (acc with <|AccessDescriptor_relsc := F; AccessDescriptor_limitedordered := F|>) ⇒
  ∃tags.
    Mem_set 0w 8 acc (v:word64) a =
      {(Value (), a with <|memstate := asl_mem (write_bytes functional_storage 8 0w (w2w v) s).mem;
                          tagstate := tags|>)}
Proof
  simp_tac std_ss [plain_acc_def] >> strip_tac >>
  store_step >> store_step >> store_step >> store_step >>
  store_step >> store_step >> store_step >> store_step >>
  store_step >> store_step >> store_step >> store_step >>
  store_step >> store_step >> store_step >> store_step >>
  store_step >> store_step >> store_step >> store_step >>
  store_step >> store_step >> store_step >> store_step >>
  store_step >> store_step >> store_step >> store_step >>
  store_step >> store_step >> store_step >> store_step >>
  store_step >> store_step >> store_step >> store_step >>
  store_step >> store_step >> store_step >> store_step >>
  store_step >> store_step >> store_step >> store_step >>
  store_step >> store_step >> store_step >> store_step >>
  store_step >> store_step >> store_step >> store_step >>
  store_step >> store_step >> store_step >> store_step >>
  store_step >> store_step >> store_step >> store_step >>
  store_step >> store_step >> store_step >> store_step >>
  store_step >> store_step >> store_step >> store_step >>
  store_step >> store_step >> store_step >> store_step >>
  store_step >> store_step >> store_step >> store_step >>
  store_step >> store_step >> store_step >> store_step >>
  store_step >> store_step >> store_step >> store_step >>
  store_step >> store_step >> store_step >> store_step >>
  simp (write_byte_at_zero @
    [sail2_state_monadTheory.sequential_state_component_equality, listTheory.FOLDL,
     lem_listTheory.list_combine_def, integer_wordTheory.i2w_pos, bitU_cond_eq]) >>
  AP_TERM_TAC >>
  simp[numLib.SUC_RULE arm64IsaTheory.write_bytes_def, arm64IsaTheory.functional_storage_def] >>
  rpt (irule update_cong >> rpt conj_tac) >>
  blastLib.BBLAST_TAC
QED

fun ordinary_step goal ctx =
  let val old = !aslEvalLib.exec_compset
      val () = aslEvalLib.exec_compset := aslMemLib.mem_cmp
      val result = aslEvalLib.exec_step_tac (rand o lhs) goal ctx
        handle e => (aslEvalLib.exec_compset := old; raise e)
  in aslEvalLib.exec_compset := old; result end

fun result_lhs th =
  let val body = snd (dest_imp (concl th))
  in lhs (if is_exists body then snd (dest_exists body) else body) end

fun match_access t =
  List.find (fn th => can (match_term (result_lhs th)) t) [ordered_read_8, ordered_set_8]

val access_ss = srw_ss()
val state_rel_tm = ``state_rel s a``
val full_tm = ``arm64_asl_full a``

fun execute_step (asms,g) =
  let
    val access = total (aslMemLib.mem_redex (free_varsl (g :: asms))) (rand (lhs g))
    val selected = Option.mapPartial (fn t => Option.map (pair t) (match_access t)) access
  in
  case selected of
    NONE => ordinary_step (asms,g)
  | SOME (access, lemma) =>
      let val a = rand access
          val s = aslMemLib.mem_state asms a
          val v = Lib.first (fn v => fst (dest_var v) = "s") (free_vars (concl lemma))
          val (si, sty) = match_term v s
          val form = INST si (INST_TYPE sty lemma)
          val (ti, ty) = match_term (result_lhs form) access
          val th = INST ti (INST_TYPE ty form)
          val facts = List.filter (fn tm => can (match_term state_rel_tm) tm orelse
                     can (match_term full_tm) tm) asms
          val rewrites = List.concat (map (fst o aslEvalLib.assum_facts o ASSUME) facts)
          val h = fst (dest_imp (concl th))
          val checked = TAC_PROOF ((facts,h), FULL_SIMP_TAC access_ss
                           (plain_acc_def :: aslEvalLib.rel_simps @ rewrites))
          val eq = MP th checked
      in
        (if is_exists (concl eq) then CHOOSE_THEN (fn th => PURE_ONCE_REWRITE_TAC [th]) eq
         else PURE_ONCE_REWRITE_TAC [eq]) (asms,g)
      end
  end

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
