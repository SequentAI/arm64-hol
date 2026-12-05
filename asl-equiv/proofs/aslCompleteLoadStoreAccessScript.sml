Theory aslCompleteLoadStoreAccess
Ancestors aslMemLemmas
Libs aslEvalLib wordsLib

Theorem ordered_read_8:
  arm64_asl_full a ∧ (a:regstate sequential_state).memstate = asl_mem s.mem ∧
  plain_acc (acc with <|AccessDescriptor_acqpc := F; AccessDescriptor_acqsc := F;
                      AccessDescriptor_limitedordered := F; AccessDescriptor_exclusive := F|>) ⇒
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

Theorem ordered_set_8:
  arm64_asl_full a ∧ (a:regstate sequential_state).memstate = asl_mem s.mem ∧
  plain_acc (acc with <|AccessDescriptor_relsc := F; AccessDescriptor_limitedordered := F;
                      AccessDescriptor_exclusive := F|>) ⇒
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

Theorem ordered_pair_read_8:
  arm64_asl_full a ∧ (a:regstate sequential_state).memstate = asl_mem s.mem ∧
  plain_acc (acc with <|AccessDescriptor_acqpc := F; AccessDescriptor_acqsc := F;
                      AccessDescriptor_limitedordered := F; AccessDescriptor_exclusive := F|>) ⇒
  Mem_read__1 0w 8 acc T a =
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
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
  simp[numLib.SUC_RULE arm64IsaTheory.read_bytes_def,
       arm64IsaTheory.functional_storage_def, integer_wordTheory.i2w_pos] >>
  blastLib.BBLAST_TAC
QED

Theorem ordered_pair_set_8:
  arm64_asl_full a ∧ (a:regstate sequential_state).memstate = asl_mem s.mem ∧
  plain_acc (acc with <|AccessDescriptor_relsc := F; AccessDescriptor_limitedordered := F;
                      AccessDescriptor_exclusive := F|>) ⇒
  ∃tags.
    Mem_set__2 0w 8 acc T highest_first (v:word64) a =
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

Theorem ordered_read_4:
  arm64_asl_full a ∧ (a:regstate sequential_state).memstate = asl_mem s.mem ∧
  plain_acc (acc with <|AccessDescriptor_acqpc := F; AccessDescriptor_acqsc := F;
                      AccessDescriptor_limitedordered := F; AccessDescriptor_exclusive := F|>) ⇒
  Mem_read 0w 4 acc a =
    {(Value (w2w (read_bytes functional_storage 4 s 0w) : word32), a)}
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
