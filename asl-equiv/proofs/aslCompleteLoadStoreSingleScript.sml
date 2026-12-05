Theory aslCompleteLoadStoreSingle
Ancestors aslCompleteLoadStoreDecode aslCompleteCommon
Libs aslCompleteLoadStoreLib aslEvalLib wordsLib

open aslCompleteLoadStoreLib

Triviality mem_opc_fields:
  ¬mem_opc_ok (word_bit 26 w) (w2w (w >>> 22)) (w2w (w >>> 30)) ⇔
    (word_bit 26 (w:word32) ∧ word_bit 23 w ∧
      (w2w (w >>> 30) : word2) ≠ 0w) ∨
    (¬word_bit 26 w ∧ word_bit 23 w ∧ word_bit 22 w ∧ word_bit 31 w)
Proof
  `∀x:word2. (w2n x < 2 ⇔ ¬word_bit 1 x) ∧
             (x = 3w ⇔ word_bit 1 x ∧ word_bit 0 x)` by
    (gen_tac >> wordsLib.Cases_on_word_value `x` >> EVAL_TAC) >>
  `(word_bit 1 (w2w (w >>> 22) : word2) ⇔ word_bit 23 (w:word32)) ∧
   (word_bit 0 (w2w (w >>> 22) : word2) ⇔ word_bit 22 w) ∧
   (word_bit 1 (w2w (w >>> 30) : word2) ⇔ word_bit 31 w)` by
    blastLib.BBLAST_TAC >>
  Cases_on `word_bit 26 w` >> asm_simp_tac bool_ss [mem_opc_ok_def, CONJ_ASSOC]
QED

val outcome = snd o pred_setSyntax.dest_in o dest_neg

val reduce_scaled_tac =
  reduce_load_store_tac outcome ``(w:word32) && 0x3b000000w = 0x39000000w``

val no_progress_simps =
  [asl_decode_progress_def, armv9_p1Theory.IsSEE_def, armv9_p1Theory.IsExceptionTaken_def]

val close_undefined_tac = asm_simp_tac bool_ss
  [pred_setTheory.IN_SING, pairTheory.PAIR_EQ, sail2_state_monadTheory.throwS_def]

val size_opc_slices = map aslCompleteLib.slice_word [(22,2),(30,2)]

fun assume_word tm (asms,g) =
  assume_tac (aslCompleteLib.word_implies (aslCompleteLib.word_facts asms) tm) (asms,g)

fun evaluate_rejection_tac (asms,g) =
  PURE_ONCE_REWRITE_TAC [aslEvalLib.EXEC (outcome g)] (asms,g)

fun decide_dispatch_tac (asms,g) =
  let
    val guard = #1 (boolSyntax.dest_cond (outcome g))
    val truth = aslCompleteLib.word_truth (aslCompleteLib.word_facts asms) guard
  in PURE_REWRITE_TAC [truth, COND_CLAUSES] (asms,g) end

Theorem asl_load_store_scaled_rejects:
  w && 0x3b000000w = 0x39000000w ∧
  ¬mem_opc_ok (word_bit 26 w) (w2w (w >>> 22)) (w2w (w >>> 30)) ∧
  SEE_ref.read_from a.regstate = -1 ∧ asl_decode_progress res ⇒
  (res,z) ∉ DecodeA64_LoadStore pc w a
Proof
  strip_tac >>
  `res ≠ Ex (Throw (Error_Undefined ()))` by (strip_tac >> fs no_progress_simps) >>
  qpat_x_assum `¬mem_opc_ok _ _ _` (strip_assume_tac o REWRITE_RULE [mem_opc_fields]) >>
  unfold_load_store_tac >>
  reduce_scaled_tac >> reduce_scaled_tac >> reduce_scaled_tac >> reduce_scaled_tac >>
  reduce_scaled_tac >> reduce_scaled_tac >> reduce_scaled_tac >> reduce_scaled_tac >>
  reduce_scaled_tac >> reduce_scaled_tac >> reduce_scaled_tac >> reduce_scaled_tac >>
  reduce_scaled_tac >>
  rpt (decide_dispatch_tac ORELSE aslCompleteLib.dispatch_once) >>
  close_undefined_tac >>
  simp_tac bool_ss (LET_THM :: size_opc_slices) >>
  Cases_on `word_bit 22 w` >>
  (assume_word ``(w2w ((w:word32) >>> 22) : word2) = 3w`` ORELSE
   assume_word ``(w2w ((w:word32) >>> 22) : word2) = 2w``) >>
  fs[] >>
  wordsLib.Cases_on_word_value `(w2w (w >>> 30) : word2)` >> fs[] >>
  evaluate_rejection_tac >> close_undefined_tac
QED

val reduce_register_tac =
  reduce_load_store_tac outcome ``(w:word32) && 0x3b200c00w = 0x38200800w``

fun impossible_encoding_tac (asms,g) =
  CONTR_TAC (aslCompleteLib.word_implies (aslCompleteLib.word_facts asms) F) (asms,g)

fun simplify_register_fields (asms,g) =
  let val vector = ``word_bit 26 (w:word32)``
      val is_vec = ASSUME (List.find (fn t => aconv t vector orelse
        aconv t (mk_neg vector)) asms |> valOf)
  in
    qpat_x_assum `¬(mem_opc_ok _ _ _ ∧ _)`
      (STRIP_ASSUME_TAC o CONV_RULE bossLib.EVAL o REWRITE_RULE [is_vec])
      (asms,g)
  end

Theorem asl_load_store_register_rejects:
  w && 0x3b200c00w = 0x38200800w ∧
  ¬(mem_opc_ok (word_bit 26 w) (w2w (w >>> 22)) (w2w (w >>> 30)) ∧
    word_bit 1 (w2w (w >>> 13) : word3)) ∧
  SEE_ref.read_from a.regstate = -1 ∧ asl_decode_progress res ⇒
  (res,z) ∉ DecodeA64_LoadStore pc w a
Proof
  strip_tac >>
  `res ≠ Ex (Throw (Error_Undefined ()))` by (strip_tac >> fs no_progress_simps) >>
  unfold_load_store_tac >>
  reduce_register_tac >> reduce_register_tac >> reduce_register_tac >> reduce_register_tac >>
  reduce_register_tac >> reduce_register_tac >> reduce_register_tac >> reduce_register_tac >>
  reduce_register_tac >> reduce_register_tac >> reduce_register_tac >> reduce_register_tac >>
  reduce_register_tac >>
  rpt aslCompleteLib.dispatch_once >>
  close_undefined_tac >>
  Cases_on `word_bit 26 w` >>
  TRY impossible_encoding_tac >>
  wordsLib.Cases_on_word_value `(w2w (w >>> 22) : word2)` >>
  TRY impossible_encoding_tac >>
  wordsLib.Cases_on_word_value `(w2w (w >>> 30) : word2)` >>
  TRY impossible_encoding_tac >>
  wordsLib.Cases_on_word_value `(w2w (w >>> 13) : word3)` >>
  TRY impossible_encoding_tac >>
  asm_simp_tac bool_ss
    (LET_THM :: aslCompleteLib.slice_word (13,3) :: size_opc_slices) >>
  simplify_register_fields >>
  evaluate_rejection_tac >> close_undefined_tac
QED

Definition asl_load_store_single_pending_def:
  asl_load_store_single_pending (w:word32) ⇔
    w && 0x3f200400w = 0x38000400w ∧
    (¬word_bit 31 w ∨ ¬word_bit 23 w ∨ (¬word_bit 30 w ∧ ¬word_bit 22 w)) ∧
    (w2w (w >>> 5) : word5) ≠ 31w ∧
    (w2w (w >>> 5) : word5) = w2w w
End

Triviality unscaled_reject_fields:
  w && 0x3b200000w = 0x38000000w ∧ ¬asl_load_store_single_pending w ∧
  mode = (if word_bit 11 w then if word_bit 10 w then PreIndex else Unprivileged
          else if word_bit 10 w then PostIndex else Offset) ∧
  ¬(mem_opc_ok (word_bit 26 w) (w2w (w >>> 22)) (w2w (w >>> 30)) ∧
    (word_bit 26 w ⇒ mode ≠ Unprivileged) ∧
    (is_prefetch (word_bit 26 w) (w2w (w >>> 22)) (w2w (w >>> 30)) ⇒ mode = Offset) ∧
    (¬word_bit 26 w ⇒ writeback_ok mode (w2w (w >>> 5)) (w2w w))) ⇒
  (word_bit 26 w ∧ word_bit 23 w ∧ (w2w (w >>> 30) : word2) ≠ 0w) ∨
  (¬word_bit 26 w ∧ word_bit 23 w ∧ word_bit 22 w ∧ word_bit 31 w) ∨
  (word_bit 26 w ∧ word_bit 11 w ∧ ¬word_bit 10 w) ∨
  (¬word_bit 26 w ∧ word_bit 23 w ∧ ¬word_bit 22 w ∧ word_bit 31 w ∧
   word_bit 30 w ∧ (word_bit 11 w ∨ word_bit 10 w))
Proof
  `(w:word32) && 0x3f200400w = 0x38000400w ⇔
   w && 0x3b200000w = 0x38000000w ∧ ¬word_bit 26 w ∧ word_bit 10 w` by
    blastLib.BBLAST_TAC >>
  `((w2w (w >>> 22) : word2) = 2w ⇔ word_bit 23 w ∧ ¬word_bit 22 w) ∧
   ((w2w (w >>> 30) : word2) = 3w ⇔ word_bit 31 w ∧ word_bit 30 (w:word32))` by
    blastLib.BBLAST_TAC >>
  strip_tac >>
  qpat_x_assum `mode = _` SUBST_ALL_TAC >>
  Cases_on `word_bit 11 w` >> Cases_on `word_bit 10 w` >>
  Cases_on `word_bit 26 w` >>
  fs[asl_load_store_single_pending_def, mem_opc_fields,
    is_prefetch_def, writeback_ok_def, writes_back_def] >>
  metis_tac[]
QED

val reduce_unscaled_tac =
  reduce_load_store_tac outcome ``(w:word32) && 0x3b200000w = 0x38000000w``

Theorem asl_load_store_unscaled_rejects:
  w && 0x3b200000w = 0x38000000w ∧ ¬asl_load_store_single_pending w ∧
  mode = (if word_bit 11 w then if word_bit 10 w then PreIndex else Unprivileged
          else if word_bit 10 w then PostIndex else Offset) ∧
  ¬(mem_opc_ok (word_bit 26 w) (w2w (w >>> 22)) (w2w (w >>> 30)) ∧
    (word_bit 26 w ⇒ mode ≠ Unprivileged) ∧
    (is_prefetch (word_bit 26 w) (w2w (w >>> 22)) (w2w (w >>> 30)) ⇒ mode = Offset) ∧
    (¬word_bit 26 w ⇒ writeback_ok mode (w2w (w >>> 5)) (w2w w))) ∧
  SEE_ref.read_from a.regstate = -1 ∧ asl_decode_progress res ⇒
  (res,z) ∉ DecodeA64_LoadStore pc w a
Proof
  strip_tac >>
  `res ≠ Ex (Throw (Error_Undefined ()))` by (strip_tac >> fs no_progress_simps) >>
  drule_all_then assume_tac unscaled_reject_fields >>
  unfold_load_store_tac >>
  reduce_unscaled_tac >> reduce_unscaled_tac >> reduce_unscaled_tac >> reduce_unscaled_tac >>
  reduce_unscaled_tac >> reduce_unscaled_tac >> reduce_unscaled_tac >> reduce_unscaled_tac >>
  reduce_unscaled_tac >> reduce_unscaled_tac >> reduce_unscaled_tac >> reduce_unscaled_tac >>
  reduce_unscaled_tac >>
  rpt aslCompleteLib.dispatch_once >>
  close_undefined_tac >>
  qpat_x_assum `(word_bit 26 w ∧ _) ∨ _` strip_assume_tac >>
  TRY impossible_encoding_tac >>
  simp_tac bool_ss (LET_THM :: size_opc_slices) >>
  Cases_on `word_bit 22 w` >>
  (assume_word ``(w2w ((w:word32) >>> 22) : word2) = 3w`` ORELSE
   assume_word ``(w2w ((w:word32) >>> 22) : word2) = 2w``) >>
  asm_rewrite_tac [] >>
  wordsLib.Cases_on_word_value `(w2w (w >>> 30) : word2)` >>
  fs[] >>
  evaluate_rejection_tac >> close_undefined_tac
QED
