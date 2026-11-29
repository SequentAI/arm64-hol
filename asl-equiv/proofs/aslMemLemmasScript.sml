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

Theorem aligned4_add4:
  (1 >< 0) (a:word64) = (0w:word2) ⇒ (1 >< 0) (a + 4w) = (0w:word2)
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
   aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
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
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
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
   aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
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
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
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
   aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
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
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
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
   aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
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
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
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
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   simp[sail2_state_monadTheory.sequential_state_component_equality,
        listTheory.FOLDL, lem_listTheory.list_combine_def, aligned8_w2n, aligned8_add8, aligned16_w2n,
        integer_wordTheory.i2w_pos, asl_mem_update, bitU_cond_eq] >>
   AP_TERM_TAC >>
   simp[numLib.SUC_RULE arm64IsaTheory.write_bytes_def,
        arm64IsaTheory.functional_storage_def] >>
   rpt (irule update_cong >> rpt conj_tac) >>
   blastLib.BBLAST_TAC)
QED

(* Reading m + n bytes reads m, then n more above them. *)
Theorem read_bytes_add:
  ∀m n a. read_bytes ops (m + n) s a =
          read_bytes ops m s a || read_bytes ops n s (a + n2w m) << (8 * m)
Proof
  Induct >> simp[arm64IsaTheory.read_bytes_def, arithmeticTheory.ADD_CLAUSES] >>
  rpt gen_tac >>
  `a + n2w m + 1w = a + n2w (SUC m)`
    by (rewrite_tac[GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w,
                    arithmeticTheory.ADD1] >> simp[]) >>
  simp[GSYM wordsTheory.LSL_BITWISE, wordsTheory.LSL_ADD, wordsTheory.WORD_OR_ASSOC,
       arithmeticTheory.MULT_SUC]
QED

Theorem read_bytes_16:
  read_bytes ops 16 s a = read_bytes ops 8 s a || read_bytes ops 8 s (a + 8w) << 64
Proof
  rewrite_tac[SIMP_RULE arith_ss [] (Q.SPECL [`8`, `8`] read_bytes_add)]
QED

Theorem read_bytes_8:
  read_bytes ops 8 s a = read_bytes ops 4 s a || read_bytes ops 4 s (a + 4w) << 32
Proof
  rewrite_tac[SIMP_RULE arith_ss [] (Q.SPECL [`4`, `4`] read_bytes_add)]
QED

(* The bytes read fill only the low bits. *)
Theorem read_bytes_1_bound:
  read_bytes ops 1 s a >>> 8 = 0w
Proof
  simp[numLib.SUC_RULE arm64IsaTheory.read_bytes_def] >> blastLib.BBLAST_TAC
QED

Theorem read_bytes_2_bound:
  read_bytes ops 2 s a >>> 16 = 0w
Proof
  simp[numLib.SUC_RULE arm64IsaTheory.read_bytes_def] >> blastLib.BBLAST_TAC
QED

Theorem read_bytes_4_bound:
  read_bytes ops 4 s a >>> 32 = 0w
Proof
  simp[numLib.SUC_RULE arm64IsaTheory.read_bytes_def] >> blastLib.BBLAST_TAC
QED

Theorem read_bytes_8_bound:
  read_bytes ops 8 s a >>> 64 = 0w
Proof
  simp[numLib.SUC_RULE arm64IsaTheory.read_bytes_def] >> blastLib.BBLAST_TAC
QED

Theorem sing_value_cong[local]:
  x = y ⇒ {(Value x, st)} = {(Value y, st)}
Proof
  simp[]
QED

Theorem byte_v2w[local]:
  v2w [b ' 7; b ' 6; b ' 5; b ' 4; b ' 3; b ' 2; b ' 1; b ' 0] = (b:word8)
Proof
  blastLib.BBLAST_TAC
QED

(* The specification's unaligned 16-byte load, which inserts the bytes
   into an unknown word one at a time, as arm64-hol reads them: bit by
   bit, since bit-blasting all 128 bits at once takes too long. *)
Theorem byte_insert_16[local]:
  bit_field_insert 127 120 (b15:word8)
      (bit_field_insert 119 112 (b14:word8)
      (bit_field_insert 111 104 (b13:word8)
      (bit_field_insert 103 96 (b12:word8)
      (bit_field_insert 95 88 (b11:word8)
      (bit_field_insert 87 80 (b10:word8)
      (bit_field_insert 79 72 (b9:word8)
      (bit_field_insert 71 64 (b8:word8)
      (bit_field_insert 63 56 (b7:word8)
      (bit_field_insert 55 48 (b6:word8)
      (bit_field_insert 47 40 (b5:word8)
      (bit_field_insert 39 32 (b4:word8)
      (bit_field_insert 31 24 (b3:word8)
      (bit_field_insert 23 16 (b2:word8)
      (bit_field_insert 15 8 (b1:word8)
      (bit_field_insert 7 0 (b0:word8)
      ((x:word128))))))))))))))))) =
  w2w b0 ‖ w2w b1 ≪ 8 ‖ w2w b2 ≪ 16 ‖ w2w b3 ≪ 24 ‖ w2w b4 ≪ 32 ‖ w2w b5 ≪ 40 ‖ w2w b6 ≪ 48 ‖ w2w b7 ≪ 56 ‖ w2w b8 ≪ 64 ‖ w2w b9 ≪ 72 ‖ w2w b10 ≪ 80 ‖ w2w b11 ≪ 88 ‖ w2w b12 ≪ 96 ‖ w2w b13 ≪ 104 ‖ w2w b14 ≪ 112 ‖ w2w b15 ≪ 120
Proof
  simp[fcpTheory.CART_EQ] >> rpt strip_tac >>
  simp[wordsTheory.bit_field_insert_def, wordsTheory.word_modify_def, fcpTheory.FCP_BETA,
       wordsTheory.word_or_def, wordsTheory.word_lsl_def, wordsTheory.w2w] >>
  Cases_on `i < 8` >- simp[] >>
  Cases_on `i < 16` >- simp[] >>
  Cases_on `i < 24` >- simp[] >>
  Cases_on `i < 32` >- simp[] >>
  Cases_on `i < 40` >- simp[] >>
  Cases_on `i < 48` >- simp[] >>
  Cases_on `i < 56` >- simp[] >>
  Cases_on `i < 64` >- simp[] >>
  Cases_on `i < 72` >- simp[] >>
  Cases_on `i < 80` >- simp[] >>
  Cases_on `i < 88` >- simp[] >>
  Cases_on `i < 96` >- simp[] >>
  Cases_on `i < 104` >- simp[] >>
  Cases_on `i < 112` >- simp[] >>
  Cases_on `i < 120` >- simp[] >>
  simp[]
QED

(* Reading 16 bytes, byte by byte. *)
Theorem read_bytes_16_bytes[local]:
  read_bytes ops 16 s a =
  (w2w (ops.get_byte s.mem a) : word128) ‖
  w2w (ops.get_byte s.mem (a + 1w)) ≪ 8 ‖
  w2w (ops.get_byte s.mem (a + 2w)) ≪ 16 ‖
  w2w (ops.get_byte s.mem (a + 3w)) ≪ 24 ‖
  w2w (ops.get_byte s.mem (a + 4w)) ≪ 32 ‖
  w2w (ops.get_byte s.mem (a + 5w)) ≪ 40 ‖
  w2w (ops.get_byte s.mem (a + 6w)) ≪ 48 ‖
  w2w (ops.get_byte s.mem (a + 7w)) ≪ 56 ‖
  w2w (ops.get_byte s.mem (a + 8w)) ≪ 64 ‖
  w2w (ops.get_byte s.mem (a + 9w)) ≪ 72 ‖
  w2w (ops.get_byte s.mem (a + 10w)) ≪ 80 ‖
  w2w (ops.get_byte s.mem (a + 11w)) ≪ 88 ‖
  w2w (ops.get_byte s.mem (a + 12w)) ≪ 96 ‖
  w2w (ops.get_byte s.mem (a + 13w)) ≪ 104 ‖
  w2w (ops.get_byte s.mem (a + 14w)) ≪ 112 ‖
  w2w (ops.get_byte s.mem (a + 15w)) ≪ 120
Proof
  simp_tac (bool_ss ++ numSimps.REDUCE_ss)
    [numLib.SUC_RULE arm64IsaTheory.read_bytes_def, GSYM wordsTheory.LSL_BITWISE,
     wordsTheory.LSL_ADD, GSYM wordsTheory.WORD_OR_ASSOC, wordsTheory.ZERO_SHIFT,
     wordsTheory.WORD_OR_CLAUSES, GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w]
QED

Theorem functional_storage_get_byte[local]:
  functional_storage.get_byte m a = m a
Proof
  simp[arm64IsaTheory.functional_storage_def]
QED

(* A byte the specification's unaligned load inserts into its result, as
   bit_field_insert, which rewrites to word operations. *)
val BYTE_INSERT_CONV =
  RATOR_CONV (REWR_CONV (GSYM (SPEC_ALL wordsTheory.bit_field_insert_def)))

Theorem byte_v2w_w2w[local]:
  v2w [b ' 7; b ' 6; b ' 5; b ' 4; b ' 3; b ' 2; b ' 1; b ' 0] = (w2w (b:word8) : word128)
Proof
  blastLib.BBLAST_TAC
QED

(* v2w of a list of the bits of bytes, as the bytes shifted into place. *)
fun V2W_BYTES_CONV t =
  let
    val (l, ty) = listSyntax.dest_list (rand t)
  in
    if length l = 8 then REWR_CONV byte_v2w_w2w t
    else
      let
        val app = listSyntax.mk_append (listSyntax.mk_list (List.take (l, 8), ty),
                                        listSyntax.mk_list (List.drop (l, 8), ty))
        val eq = SYM (listLib.APPEND_CONV app)
      in
        (RAND_CONV (K eq) THENC REWR_CONV bitstringTheory.v2w_append THENC
         RATOR_CONV (RAND_CONV (RAND_CONV listLib.LENGTH_CONV THENC
                                RATOR_CONV (RAND_CONV (REWR_CONV byte_v2w_w2w)))) THENC
         RAND_CONV V2W_BYTES_CONV) t
      end
  end

(* The end of a 16-byte read: the bytes the specification puts together,
   as arm64-hol reads them. *)
val read_16_close_tac =
  irule sing_value_cong >>
  CONV_TAC (LAND_CONV (DEPTH_CONV BYTE_INSERT_CONV)) >>
  rewrite_tac[byte_v2w, byte_insert_16, integer_wordTheory.i2w_pos, wordsTheory.w2w_id,
              read_bytes_16_bytes, functional_storage_get_byte] >>
  CONV_TAC (LAND_CONV V2W_BYTES_CONV) >>
  simp_tac (bool_ss ++ numSimps.REDUCE_ss)
    [GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w, wordsTheory.WORD_ADD_0,
     AC wordsTheory.WORD_OR_ASSOC wordsTheory.WORD_OR_COMM]

Theorem Mem_read_16:
  arm64_asl_ok asl ∧ (asl:regstate sequential_state).memstate = asl_mem s.mem ∧
  plain_acc acc ⇒
  Mem_read a 16 acc asl =
    {(Value (w2w (read_bytes functional_storage 16 s a) : word128), asl)}
Proof
  simp_tac std_ss [plain_acc_def] >> rpt strip_tac >>
  (Cases_on `(2 >< 0) a = 0w:word3` >| [Cases_on `(3 >< 0) a = 0w:word4`, ALL_TAC]) >>~-
  ([`Mem_read _ _ _ _`],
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
   aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
   read_16_close_tac)
QED

(* The specification's pair transfers, as one access of both registers. *)

Theorem Mem_read_pair_8:
  arm64_asl_ok asl ∧ (asl:regstate sequential_state).memstate = asl_mem s.mem ∧
  plain_acc acc ⇒
  Mem_read__1 a 8 acc T asl =
    {(Value (w2w (read_bytes functional_storage 8 s a) : word64), asl)}
Proof
  simp_tac std_ss [plain_acc_def] >> rpt strip_tac >>
  (Cases_on `(1 >< 0) a = 0w:word2` >| [Cases_on `(2 >< 0) a = 0w:word3`, ALL_TAC]) >>~-
  ([`Mem_read__1 _ _ _ _ _`],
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
   aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
   simp[numLib.SUC_RULE arm64IsaTheory.read_bytes_def,
        arm64IsaTheory.functional_storage_def, integer_wordTheory.i2w_pos] >>
   blastLib.BBLAST_TAC)
QED

Theorem Mem_read_pair_16:
  arm64_asl_ok asl ∧ (asl:regstate sequential_state).memstate = asl_mem s.mem ∧
  plain_acc acc ⇒
  Mem_read__1 a 16 acc T asl =
    {(Value (w2w (read_bytes functional_storage 16 s a) : word128), asl)}
Proof
  simp_tac std_ss [plain_acc_def] >> rpt strip_tac >>
  (Cases_on `(2 >< 0) a = 0w:word3` >| [Cases_on `(3 >< 0) a = 0w:word4`, ALL_TAC]) >>~-
  ([`Mem_read__1 _ _ _ _ _`],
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
   aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
   aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >> aslEvalLib.EXEC_LHS_STEP_TAC >>
   read_16_close_tac)
QED

Theorem Mem_set_pair_8:
  arm64_asl_ok asl ∧ (asl:regstate sequential_state).memstate = asl_mem s.mem ∧
  plain_acc acc ⇒
  ∃tags.
    Mem_set__1 a 8 acc T (v : word64) asl =
      {(Value (),
         asl with <| memstate :=
                       asl_mem (write_bytes functional_storage 8 a (w2w v) s).mem;
                     tagstate := tags |>)}
Proof
  simp_tac std_ss [plain_acc_def] >> rpt strip_tac >>
  (Cases_on `(1 >< 0) a = 0w:word2` >| [Cases_on `(2 >< 0) a = 0w:word3`, ALL_TAC]) >>~-
  ([`Mem_set__1 _ _ _ _ _ _`],
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   simp[sail2_state_monadTheory.sequential_state_component_equality,
        listTheory.FOLDL, lem_listTheory.list_combine_def, aligned8_w2n, aligned8_add8, aligned16_w2n,
        aligned4_w2n, aligned4_add4, integer_wordTheory.i2w_pos, asl_mem_update, bitU_cond_eq] >>
   AP_TERM_TAC >>
   simp[numLib.SUC_RULE arm64IsaTheory.write_bytes_def,
        arm64IsaTheory.functional_storage_def] >>
   rpt (irule update_cong >> rpt conj_tac) >>
   blastLib.BBLAST_TAC)
QED

Theorem Mem_set_pair_16:
  arm64_asl_ok asl ∧ (asl:regstate sequential_state).memstate = asl_mem s.mem ∧
  plain_acc acc ⇒
  ∃tags.
    Mem_set__1 a 16 acc T (v : word128) asl =
      {(Value (),
         asl with <| memstate :=
                       asl_mem (write_bytes functional_storage 16 a (w2w v) s).mem;
                     tagstate := tags |>)}
Proof
  simp_tac std_ss [plain_acc_def] >> rpt strip_tac >>
  (Cases_on `(2 >< 0) a = 0w:word3` >| [Cases_on `(3 >< 0) a = 0w:word4`, ALL_TAC]) >>~-
  ([`Mem_set__1 _ _ _ _ _ _`],
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >> SET_STEP_TAC >>
   simp[sail2_state_monadTheory.sequential_state_component_equality,
        listTheory.FOLDL, lem_listTheory.list_combine_def, aligned8_w2n, aligned8_add8, aligned16_w2n,
        aligned4_w2n, aligned4_add4, integer_wordTheory.i2w_pos, asl_mem_update, bitU_cond_eq] >>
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

(* The specification's vector registers are a list, highest first: the
   element vreg_rel relates to register k, as the specification indexes
   it. *)
Theorem vreg_index:
  k < 32 ⇒ Num (ABS (31 − &k)) = 31 − k ∧ ¬(31 − &k < 0i)
Proof
  strip_tac >> reverse conj_tac >- intLib.ARITH_TAC >>
  `31 − &k = &(31 − k) : int` by simp[integerTheory.INT_SUB] >> simp[]
QED

(* A vector register's low 128 bits after a write of its low k + 1 bits,
   from a value b of at least k + 1 bits, that zeroes the bits above them up
   to 128 (by the mask m). *)
Theorem vreg_write_low:
  k < 128 ∧ k < dimindex(:'a) ∧ (127 >< SUC k) (m : 2048 word) = 0w : word128 ⇒
  (w2w (word_modify (λi. COND (i ≤ k) ((b : 'a word) ' i)) (m && z)) : word128) =
  (k -- 0) (w2w b)
Proof
  strip_tac >>
  srw_tac [fcpLib.FCP_ss] [wordsTheory.w2w, wordsTheory.word_modify_def,
                           wordsTheory.word_and_def, wordsTheory.word_bits_def] >>
  `i < 2048` by simp[] >> simp[fcpTheory.FCP_BETA, wordsTheory.w2w] >>
  Cases_on `i ≤ k` >> simp[] >>
  qpat_x_assum `_ = 0w` mp_tac >>
  srw_tac [fcpLib.FCP_ss] [wordsTheory.word_extract_def, wordsTheory.word_bits_def,
                           wordsTheory.w2w] >>
  first_x_assum (qspec_then `i − SUC k` mp_tac) >> simp[fcpTheory.FCP_BETA, wordsTheory.word_0]
QED

(* A vector write reads the register it writes: the second update wins. *)
Theorem LUPDATE_LUPDATE_same:
  LUPDATE a n (LUPDATE b n l) = LUPDATE a n l
Proof
  rw[listTheory.LIST_EQ_REWRITE, listTheory.EL_LUPDATE] >> rw[]
QED

(* The index of Num_ABS_31_w2n, as simp leaves it when it reaches it
   first. *)
Theorem vreg_index_cond:
  (if 31 − &w2n (n:word5) < 0i then 0 else 31 − w2n n) = 31 − w2n n
Proof
  assume_tac (Q.ISPEC `n:word5` wordsTheory.w2n_lt) >> fs[vreg_index]
QED

Theorem access_list_dec_32:
  LENGTH (l:'a list) = 32 ∧ k < 32 ⇒ access_list_dec l (&k) = EL (31 - k) l
Proof
  rw[sail2_valuesTheory.access_list_dec_def, sail2_valuesTheory.access_list_inc_def,
     sail2_valuesTheory.nat_of_int_def, vreg_index]
QED

(* A SIMD&FP register, as the relation gives it from the specification's
   vector registers. *)
Theorem vreg_rel_el:
  LENGTH (z:'b word list) = 32 ∧
  (∀n. n < 32 ⇒ v (n2w n) : 'a word = w2w (access_list_dec z (&n))) ⇒
  v (t:word5) = w2w (EL (31 − w2n t) z)
Proof
  rw[] >> `w2n t < 32` by (Cases_on `t` >> fs[]) >>
  first_x_assum (qspec_then `w2n t` mp_tac) >> simp[access_list_dec_32]
QED

(* The low 128 and 64 bits of the specification's vector registers, as the
   relation gives them: a store's elements, read from arm64-hol's 128-bit
   registers rather than from the specification's 2048-bit ones. *)
Theorem vreg_rel_extract:
  LENGTH (z:2048 word list) = 32 ∧
  (∀n. n < 32 ⇒ v (n2w n) : word128 = w2w (access_list_dec z (&n))) ⇒
  (∀t:word5. (127 >< 0) (EL (31 − w2n t) z) : word128 = v t) ∧
  (∀t:word5. (63 >< 0) (EL (31 − w2n t) z) : word64 = w2w (v t))
Proof
  strip_tac >> drule_all vreg_rel_el >> disch_then (fn th => rewrite_tac [th]) >>
  srw_tac [fcpLib.FCP_ss] [wordsTheory.word_extract_def, wordsTheory.word_bits_def,
                           wordsTheory.w2w] >>
  `i < 2048` by simp[] >> simp[fcpTheory.FCP_BETA, wordsTheory.w2w]
QED

(* Writing 16 bytes, byte by byte. *)
Theorem write_bytes_16:
  write_bytes ops 16 a v s =
  s with mem :=
    ops.put_byte (a + 15w) (w2w (v >>> 120))
      (ops.put_byte (a + 14w) (w2w (v >>> 112))
      (ops.put_byte (a + 13w) (w2w (v >>> 104))
      (ops.put_byte (a + 12w) (w2w (v >>> 96))
      (ops.put_byte (a + 11w) (w2w (v >>> 88))
      (ops.put_byte (a + 10w) (w2w (v >>> 80))
      (ops.put_byte (a + 9w) (w2w (v >>> 72))
      (ops.put_byte (a + 8w) (w2w (v >>> 64))
      (ops.put_byte (a + 7w) (w2w (v >>> 56))
      (ops.put_byte (a + 6w) (w2w (v >>> 48))
      (ops.put_byte (a + 5w) (w2w (v >>> 40))
      (ops.put_byte (a + 4w) (w2w (v >>> 32))
      (ops.put_byte (a + 3w) (w2w (v >>> 24))
      (ops.put_byte (a + 2w) (w2w (v >>> 16))
      (ops.put_byte (a + 1w) (w2w (v >>> 8))
      (ops.put_byte a (w2w v) s.mem)))))))))))))))
Proof
  simp[numLib.SUC_RULE arm64IsaTheory.write_bytes_def, wordsTheory.LSR_ADD]
QED

(* The memory a store of 1 to 8 bytes leaves, byte by byte. *)
Theorem write_bytes_mem_1:
  (write_bytes ops 1 a v s).mem =
    ops.put_byte a (w2w v) s.mem
Proof
  simp[numLib.SUC_RULE arm64IsaTheory.write_bytes_def, wordsTheory.LSR_ADD]
QED

Theorem write_bytes_mem_2:
  (write_bytes ops 2 a v s).mem =
    ops.put_byte (a + 1w) (w2w (v >>> 8))
      (ops.put_byte a (w2w v) s.mem)
Proof
  simp[numLib.SUC_RULE arm64IsaTheory.write_bytes_def, wordsTheory.LSR_ADD]
QED

Theorem write_bytes_mem_4:
  (write_bytes ops 4 a v s).mem =
    ops.put_byte (a + 3w) (w2w (v >>> 24))
      (ops.put_byte (a + 2w) (w2w (v >>> 16))
      (ops.put_byte (a + 1w) (w2w (v >>> 8))
      (ops.put_byte a (w2w v) s.mem)))
Proof
  simp[numLib.SUC_RULE arm64IsaTheory.write_bytes_def, wordsTheory.LSR_ADD]
QED

Theorem write_bytes_mem_8:
  (write_bytes ops 8 a v s).mem =
    ops.put_byte (a + 7w) (w2w (v >>> 56))
      (ops.put_byte (a + 6w) (w2w (v >>> 48))
      (ops.put_byte (a + 5w) (w2w (v >>> 40))
      (ops.put_byte (a + 4w) (w2w (v >>> 32))
      (ops.put_byte (a + 3w) (w2w (v >>> 24))
      (ops.put_byte (a + 2w) (w2w (v >>> 16))
      (ops.put_byte (a + 1w) (w2w (v >>> 8))
      (ops.put_byte a (w2w v) s.mem)))))))
Proof
  simp[numLib.SUC_RULE arm64IsaTheory.write_bytes_def, wordsTheory.LSR_ADD]
QED

(* A multiple-structure store changes only memory. *)
Theorem scatter_fields:
  ∀elems a v s.
    (scatter ops elems bytes stride a v s).regs = s.regs ∧
    (scatter ops elems bytes stride a v s).sp = s.sp ∧
    (scatter ops elems bytes stride a v s).pc = s.pc ∧
    (scatter ops elems bytes stride a v s).nzcv = s.nzcv ∧
    (scatter ops elems bytes stride a v s).vregs = s.vregs ∧
    (scatter ops elems bytes stride a v s).perms = s.perms
Proof
  Induct >> simp[arm64IsaTheory.scatter_def, write_bytes_fields]
QED

Theorem store_vectors_fields:
  ∀k s.
    (store_vectors ops k t gap elems bytes stride shift a s).regs = s.regs ∧
    (store_vectors ops k t gap elems bytes stride shift a s).sp = s.sp ∧
    (store_vectors ops k t gap elems bytes stride shift a s).pc = s.pc ∧
    (store_vectors ops k t gap elems bytes stride shift a s).nzcv = s.nzcv ∧
    (store_vectors ops k t gap elems bytes stride shift a s).vregs = s.vregs ∧
    (store_vectors ops k t gap elems bytes stride shift a s).perms = s.perms
Proof
  Induct >> simp[arm64IsaTheory.store_vectors_def, scatter_fields]
QED

Theorem load_extend_0:
  load_extend 0w bytes v = w2w v
Proof
  simp[arm64IsaTheory.load_extend_def]
QED

(* The specification's integer_subrange of a register number, which
   evaluation would otherwise expand bit by bit on a symbolic integer (the
   prefetch operation PRFM takes from Rt, say). *)
Theorem integer_subrange_w2n_5:
  integer_subrange (&w2n (w:word5)) 4 0 = w
Proof
  wordsLib.Cases_on_word_value `w` >>~- ([`integer_subrange _ _ _ = _`], EVAL_TAC)
QED

(* A vector register number the specification computes modulo 32 (the
   registers of a multiple-structure transfer, say), as a register number,
   so that evaluation reads the register rather than expanding the
   division. *)
Theorem int_mod_w2n_5:
  &w2n (w:word5) % 32 = &w2n w
Proof
  Cases_on `w` >> fs[integerTheory.INT_MOD]
QED

Theorem int_mod_w2n_5_add:
  (&w2n (w:word5) + &n) % 32 = &w2n (w + n2w n)
Proof
  Cases_on `w` >> fs[integerTheory.INT_ADD, integerTheory.INT_MOD, wordsTheory.word_add_n2w]
QED

Theorem fmod_int_w2n_5:
  fmod_int (&w2n (w:word5)) 32 = &w2n w
Proof
  Cases_on `w` >> rename1 `k < dimword _` >>
  fs[armv9_p1Theory.fmod_int_def, armv9_p1Theory.fdiv_int_def, sail2_valuesTheory.tdiv_int_def,
       integerTheory.INT_DIV] >>
  intLib.ARITH_TAC
QED

Theorem fmod_int_w2n_5_add:
  fmod_int (&w2n (w:word5) + &n) 32 = &w2n (w + n2w n)
Proof
  Cases_on `w` >> rename1 `k < dimword _` >>
  fs[armv9_p1Theory.fmod_int_def, armv9_p1Theory.fdiv_int_def, sail2_valuesTheory.tdiv_int_def,
       integerTheory.INT_ADD, integerTheory.INT_DIV, wordsTheory.word_add_n2w] >>
  intLib.ARITH_TAC
QED

(* A prefetch is a hint: whatever its operation, the specification's
   Prefetch changes nothing and cannot fail, as arm64-hol's PRFM. *)
Theorem Prefetch_returnS:
  Prefetch a (w:word5) = returnS ()
Proof
  CONV_TAC FUN_EQ_CONV >> gen_tac >> wordsLib.Cases_on_word_value `w` >>~-
  ([`Prefetch _ _ _ = _`], CONV_TAC aslEvalLib.EXEC >> simp[])
QED
