(* Word and state equations for the A64 transfer simulations. *)
Theory aslMemLemmas
Ancestors aslLemmas
Libs wordsLib intLib aslEvalLib

(* The access descriptor of an ordinary EL0 load or store of general or
   SIMD&FP registers: what CreateAccDescGPR and CreateAccDescASIMD make of
   it under arm64_asl_ok. *)
Definition plain_acc_def:
  plain_acc acc ⇔
    (acc.AccessDescriptor_acctype = AccessType_GPR ∨
     acc.AccessDescriptor_acctype = AccessType_ASIMD) ∧
    acc.AccessDescriptor_el = 0w ∧ acc.AccessDescriptor_ss = SS_NonSecure ∧
    acc.AccessDescriptor_pan ∧ ¬acc.AccessDescriptor_acqsc ∧
    ¬acc.AccessDescriptor_acqpc ∧ ¬acc.AccessDescriptor_relsc ∧
    ¬acc.AccessDescriptor_limitedordered ∧ ¬acc.AccessDescriptor_exclusive ∧
    ¬acc.AccessDescriptor_atomicop ∧ ¬acc.AccessDescriptor_transactional ∧
    ¬acc.AccessDescriptor_nonfault ∧ ¬acc.AccessDescriptor_firstfault ∧
    ¬acc.AccessDescriptor_first ∧ ¬acc.AccessDescriptor_contiguous ∧
    ¬acc.AccessDescriptor_streamingsve ∧ ¬acc.AccessDescriptor_ls64 ∧
    ¬acc.AccessDescriptor_mops ∧ ¬acc.AccessDescriptor_rcw ∧
    ¬acc.AccessDescriptor_rcws ∧ ¬acc.AccessDescriptor_a32lsmd ∧
    ¬acc.AccessDescriptor_tagaccess
End

Theorem update_cong:
  a = a' ∧ b = b' ∧ m = m' ⇒ (a =+ b) m = (a' =+ b') m'
Proof
  simp[]
QED

(* The bytes of an aligned access do not wrap around the address space. *)
Theorem aligned2_w2n:
  (0 >< 0) (a:word64) = (0w:word1) ⇒ w2n a + 1 = w2n (a + 1w)
Proof
  strip_tac >>
  `a <=+ 0xFFFFFFFFFFFFFFFEw` by (pop_assum mp_tac >> blastLib.BBLAST_TAC) >>
  fs[wordsTheory.WORD_LS, wordsTheory.word_add_def]
QED

Theorem aligned4_w2n:
  (1 >< 0) (a:word64) = (0w:word2) ⇒
  w2n a + 1 = w2n (a + 1w) ∧ w2n a + 2 = w2n (a + 2w) ∧ w2n a + 3 = w2n (a + 3w)
Proof
  strip_tac >>
  `a <=+ 0xFFFFFFFFFFFFFFFCw` by (pop_assum mp_tac >> blastLib.BBLAST_TAC) >>
  fs[wordsTheory.WORD_LS, wordsTheory.word_add_def]
QED

Theorem aligned8_add8:
  (2 >< 0) (a:word64) = (0w:word3) ⇒ (2 >< 0) (a + 8w) = (0w:word3)
Proof
  blastLib.BBLAST_TAC
QED

Theorem aligned16_w2n:
  (3 >< 0) (a:word64) = (0w:word4) ⇒
  ∀k. 0 < k ∧ k < 16 ⇒ w2n a + k = w2n (a + n2w k)
Proof
  strip_tac >>
  `a <=+ 0xFFFFFFFFFFFFFFF0w` by (pop_assum mp_tac >> blastLib.BBLAST_TAC) >>
  fs[wordsTheory.WORD_LS, wordsTheory.word_add_def]
QED

(* The configuration does not depend on memory or allocation tags. *)
Theorem arm64_asl_ok_memstate:
  arm64_asl_ok (asl with memstate := m) ⇔ arm64_asl_ok asl
Proof
  simp[arm64_asl_ok_def, arm64_asl_config_def]
QED

Theorem arm64_asl_ok_tagstate:
  arm64_asl_ok (asl with tagstate := t) ⇔ arm64_asl_ok asl
Proof
  simp[arm64_asl_ok_def, arm64_asl_config_def]
QED

(* One evaluation slice of the specification's store. *)
val SET_STEP_TAC = aslEvalLib.exec_step_tac (lhs o snd o dest_exists);

(* Loads and stores of 1, 2, 4, 8 and 16 bytes, at any address, as
   arm64-hol reads and writes memory. *)
Theorem Mem_read_1:
  arm64_asl_ok asl ∧ (asl:regstate sequential_state).memstate = asl_mem s.mem ∧
  plain_acc acc ⇒
  Mem_read a 1 acc asl =
    {(Value (w2w (read_bytes functional_storage 1 s a) : word8), asl)}
Proof
  simp_tac std_ss [plain_acc_def] >> rpt strip_tac >>~-
  ([`Mem_read _ _ _ _`],
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   simp[numLib.SUC_RULE arm64IsaTheory.read_bytes_def,
        arm64IsaTheory.functional_storage_def, integer_wordTheory.i2w_pos] >>
   blastLib.BBLAST_TAC)
QED

Theorem Mem_set_1:
  arm64_asl_ok asl ∧ (asl:regstate sequential_state).memstate = asl_mem s.mem ∧
  plain_acc acc ⇒
  ∃tags.
    Mem_set a 1 acc (v : word8) asl =
      {(Value (),
         asl with <| memstate :=
                       asl_mem (write_bytes functional_storage 1 a (w2w v) s).mem;
                     tagstate := tags |>)}
Proof
  simp_tac std_ss [plain_acc_def] >> rpt strip_tac >>~-
  ([`Mem_set _ _ _ _ _`],
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   simp[sail2_state_monadTheory.sequential_state_component_equality,
        listTheory.FOLDL, lem_listTheory.list_combine_def,
        integer_wordTheory.i2w_pos, asl_mem_update, bitU_cond_eq] >>
   AP_TERM_TAC >>
   simp[numLib.SUC_RULE arm64IsaTheory.write_bytes_def,
        arm64IsaTheory.functional_storage_def] >>
   rpt (irule update_cong >> rpt conj_tac) >>
   blastLib.BBLAST_TAC)
QED

Theorem Mem_read_2:
  arm64_asl_ok asl ∧ (asl:regstate sequential_state).memstate = asl_mem s.mem ∧
  plain_acc acc ⇒
  Mem_read a 2 acc asl =
    {(Value (w2w (read_bytes functional_storage 2 s a) : word16), asl)}
Proof
  simp_tac std_ss [plain_acc_def] >> rpt strip_tac >>
  Cases_on `(0 >< 0) a = 0w:word1` >>~-
  ([`Mem_read _ _ _ _`],
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   simp[numLib.SUC_RULE arm64IsaTheory.read_bytes_def,
        arm64IsaTheory.functional_storage_def, integer_wordTheory.i2w_pos] >>
   blastLib.BBLAST_TAC)
QED

Theorem Mem_set_2:
  arm64_asl_ok asl ∧ (asl:regstate sequential_state).memstate = asl_mem s.mem ∧
  plain_acc acc ⇒
  ∃tags.
    Mem_set a 2 acc (v : word16) asl =
      {(Value (),
         asl with <| memstate :=
                       asl_mem (write_bytes functional_storage 2 a (w2w v) s).mem;
                     tagstate := tags |>)}
Proof
  simp_tac std_ss [plain_acc_def] >> rpt strip_tac >>
  Cases_on `(0 >< 0) a = 0w:word1` >>~-
  ([`Mem_set _ _ _ _ _`],
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   simp[sail2_state_monadTheory.sequential_state_component_equality,
        listTheory.FOLDL, lem_listTheory.list_combine_def, aligned2_w2n,
        integer_wordTheory.i2w_pos, asl_mem_update, bitU_cond_eq] >>
   AP_TERM_TAC >>
   simp[numLib.SUC_RULE arm64IsaTheory.write_bytes_def,
        arm64IsaTheory.functional_storage_def] >>
   rpt (irule update_cong >> rpt conj_tac) >>
   blastLib.BBLAST_TAC)
QED

Theorem Mem_read_4:
  arm64_asl_ok asl ∧ (asl:regstate sequential_state).memstate = asl_mem s.mem ∧
  plain_acc acc ⇒
  Mem_read a 4 acc asl =
    {(Value (w2w (read_bytes functional_storage 4 s a) : word32), asl)}
Proof
  simp_tac std_ss [plain_acc_def] >> rpt strip_tac >>
  Cases_on `(1 >< 0) a = 0w:word2` >>~-
  ([`Mem_read _ _ _ _`],
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   simp[numLib.SUC_RULE arm64IsaTheory.read_bytes_def,
        arm64IsaTheory.functional_storage_def, integer_wordTheory.i2w_pos] >>
   blastLib.BBLAST_TAC)
QED

Theorem Mem_set_4:
  arm64_asl_ok asl ∧ (asl:regstate sequential_state).memstate = asl_mem s.mem ∧
  plain_acc acc ⇒
  ∃tags.
    Mem_set a 4 acc (v : word32) asl =
      {(Value (),
         asl with <| memstate :=
                       asl_mem (write_bytes functional_storage 4 a (w2w v) s).mem;
                     tagstate := tags |>)}
Proof
  simp_tac std_ss [plain_acc_def] >> rpt strip_tac >>
  Cases_on `(1 >< 0) a = 0w:word2` >>~-
  ([`Mem_set _ _ _ _ _`],
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   simp[sail2_state_monadTheory.sequential_state_component_equality,
        listTheory.FOLDL, lem_listTheory.list_combine_def, aligned4_w2n,
        integer_wordTheory.i2w_pos, asl_mem_update, bitU_cond_eq] >>
   AP_TERM_TAC >>
   simp[numLib.SUC_RULE arm64IsaTheory.write_bytes_def,
        arm64IsaTheory.functional_storage_def] >>
   rpt (irule update_cong >> rpt conj_tac) >>
   blastLib.BBLAST_TAC)
QED

Theorem Mem_read_8:
  arm64_asl_ok asl ∧ (asl:regstate sequential_state).memstate = asl_mem s.mem ∧
  plain_acc acc ⇒
  Mem_read a 8 acc asl =
    {(Value (w2w (read_bytes functional_storage 8 s a) : word64), asl)}
Proof
  simp_tac std_ss [plain_acc_def] >> rpt strip_tac >>
  Cases_on `(2 >< 0) a = 0w:word3` >>~-
  ([`Mem_read _ _ _ _`],
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >>
   simp[numLib.SUC_RULE arm64IsaTheory.read_bytes_def,
        arm64IsaTheory.functional_storage_def, integer_wordTheory.i2w_pos] >>
   blastLib.BBLAST_TAC)
QED

Theorem Mem_set_8:
  arm64_asl_ok asl ∧ (asl:regstate sequential_state).memstate = asl_mem s.mem ∧
  plain_acc acc ⇒
  ∃tags.
    Mem_set a 8 acc (v : word64) asl =
      {(Value (),
         asl with <| memstate :=
                       asl_mem (write_bytes functional_storage 8 a (w2w v) s).mem;
                     tagstate := tags |>)}
Proof
  simp_tac std_ss [plain_acc_def] >> rpt strip_tac >>
  Cases_on `(2 >< 0) a = 0w:word3` >>~-
  ([`Mem_set _ _ _ _ _`],
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   simp[sail2_state_monadTheory.sequential_state_component_equality,
        listTheory.FOLDL, lem_listTheory.list_combine_def, aligned8_w2n,
        integer_wordTheory.i2w_pos, asl_mem_update, bitU_cond_eq] >>
   AP_TERM_TAC >>
   simp[numLib.SUC_RULE arm64IsaTheory.write_bytes_def,
        arm64IsaTheory.functional_storage_def] >>
   rpt (irule update_cong >> rpt conj_tac) >>
   blastLib.BBLAST_TAC)
QED

Theorem Mem_set_16:
  arm64_asl_ok asl ∧ (asl:regstate sequential_state).memstate = asl_mem s.mem ∧
  plain_acc acc ⇒
  ∃tags.
    Mem_set a 16 acc (v : word128) asl =
      {(Value (),
         asl with <| memstate :=
                       asl_mem (write_bytes functional_storage 16 a (w2w v) s).mem;
                     tagstate := tags |>)}
Proof
  simp_tac std_ss [plain_acc_def] >> rpt strip_tac >>
  (Cases_on `(2 >< 0) a = 0w:word3` >| [Cases_on `(3 >< 0) a = 0w:word4`, ALL_TAC]) >>~-
  ([`Mem_set _ _ _ _ _`],
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   SET_STEP_TAC >>
   simp[sail2_state_monadTheory.sequential_state_component_equality,
        listTheory.FOLDL, lem_listTheory.list_combine_def, aligned8_w2n, aligned8_add8, aligned16_w2n,
        integer_wordTheory.i2w_pos, asl_mem_update, bitU_cond_eq] >>
   AP_TERM_TAC >>
   simp[numLib.SUC_RULE arm64IsaTheory.write_bytes_def,
        arm64IsaTheory.functional_storage_def] >>
   rpt (irule update_cong >> rpt conj_tac) >>
   blastLib.BBLAST_TAC)
QED

(* arm64-hol's extension of loaded bytes, as the specification's sign and
   zero extensions. *)
Theorem load_extend_read:
  load_extend 1w 1 (read_bytes ops 1 s a) = w2w (w2w (read_bytes ops 1 s a) : word8) ∧
  load_extend 1w 2 (read_bytes ops 2 s a) = w2w (w2w (read_bytes ops 2 s a) : word16) ∧
  load_extend 1w 4 (read_bytes ops 4 s a) = w2w (w2w (read_bytes ops 4 s a) : word32) ∧
  load_extend 1w 8 v = w2w v ∧
  load_extend 2w 1 (read_bytes ops 1 s a) = sw2sw (w2w (read_bytes ops 1 s a) : word8) ∧
  load_extend 2w 2 (read_bytes ops 2 s a) = sw2sw (w2w (read_bytes ops 2 s a) : word16) ∧
  load_extend 2w 4 (read_bytes ops 4 s a) = sw2sw (w2w (read_bytes ops 4 s a) : word32) ∧
  load_extend 3w 1 (read_bytes ops 1 s a) =
    w2w (sw2sw (w2w (read_bytes ops 1 s a) : word8) : word32) ∧
  load_extend 3w 2 (read_bytes ops 2 s a) =
    w2w (sw2sw (w2w (read_bytes ops 2 s a) : word16) : word32)
Proof
  rw[arm64IsaTheory.load_extend_def, arm64IsaTheory.low_mask_def,
     numLib.SUC_RULE arm64IsaTheory.read_bytes_def] >>
  rpt (pop_assum mp_tac) >> blastLib.BBLAST_TAC
QED

(* The specification's integer_subrange of a register number, which
   evaluation would otherwise expand bit by bit on a symbolic integer (the
   prefetch operation PRFM takes from Rt, say). *)
Theorem integer_subrange_w2n_5:
  integer_subrange (&w2n (w:word5)) 4 0 = w
Proof
  wordsLib.Cases_on_word_value `w` >>~- ([`integer_subrange _ _ _ = _`], EVAL_TAC)
QED

(* A prefetch is a hint: whatever its operation, the specification's
   Prefetch changes nothing and cannot fail, as arm64-hol's PRFM. *)
Theorem Prefetch_returnS:
  Prefetch a (w:word5) = returnS ()
Proof
  CONV_TAC FUN_EQ_CONV >> gen_tac >> wordsLib.Cases_on_word_value `w` >>~-
  ([`Prefetch _ _ _ = _`], CONV_TAC aslEvalLib.EXEC >> simp[])
QED
