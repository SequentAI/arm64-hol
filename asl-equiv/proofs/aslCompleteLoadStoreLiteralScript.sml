Theory aslCompleteLoadStoreLiteral
Ancestors aslCompleteLoadStoreDecode aslCompleteCommon
Libs aslCompleteLoadStoreLib aslEvalLib wordsLib

open aslCompleteLoadStoreLib

val outcome = snd o pred_setSyntax.dest_in o dest_neg
val reduce_literal_tac =
  reduce_load_store_tac outcome ``(w:word32) && 0xff000000w = 0xdc000000w``

Theorem asl_load_store_literal_rejects:
  w && 0x3b000000w = 0x18000000w ∧
  word_bit 26 w ∧ (w2w (w >>> 30) : word2) = 3w ∧
  SEE_ref.read_from a.regstate = -1 ∧ asl_decode_progress res ⇒
  (res,z) ∉ DecodeA64_LoadStore pc w a
Proof
  strip_tac >>
  `(w:word32) && 0xff000000w = 0xdc000000w` by
    (qpat_assum `w && 0x3b000000w = 0x18000000w` mp_tac >>
     qpat_assum `word_bit 26 w` mp_tac >>
     qpat_assum `(w2w (w >>> 30):word2) = 3w` mp_tac >> blastLib.BBLAST_TAC) >>
  `res ≠ Ex (Throw (Error_Undefined ()))` by
    (strip_tac >> fs[asl_decode_progress_def, armv9_p1Theory.IsSEE_def,
                     armv9_p1Theory.IsExceptionTaken_def]) >>
  unfold_load_store_tac >>
  reduce_literal_tac >> reduce_literal_tac >> reduce_literal_tac >> reduce_literal_tac >>
  reduce_literal_tac >> reduce_literal_tac >> reduce_literal_tac >> reduce_literal_tac >>
  reduce_literal_tac >> reduce_literal_tac >> reduce_literal_tac >> reduce_literal_tac >>
  reduce_literal_tac >>
  rpt aslCompleteLib.dispatch_once >>
  asm_simp_tac bool_ss
    [sail2_state_monadTheory.throwS_def, pred_setTheory.IN_SING, pairTheory.PAIR_EQ] >>
  asm_simp_tac bool_ss [LET_THM, aslCompleteLib.slice_word (30,2)] >>
  (fn (asms,g) => PURE_ONCE_REWRITE_TAC [aslEvalLib.EXEC (outcome g)] (asms,g)) >>
  asm_simp_tac bool_ss [pred_setTheory.IN_SING, pairTheory.PAIR_EQ]
QED
