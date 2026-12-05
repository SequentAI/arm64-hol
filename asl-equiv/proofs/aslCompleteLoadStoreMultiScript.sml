Theory aslCompleteLoadStoreMulti
Ancestors aslCompleteLoadStoreDecode aslCompleteCommon
Libs aslCompleteLoadStoreLib aslEvalLib wordsLib

open aslCompleteLoadStoreLib

Triviality invalid_multi_layout:
  ¬multi_ok q (opc:word4) size ⇔
  ¬(opc = 0w ∨ opc = 2w ∨ opc = 4w ∨ opc = 6w ∨ opc = 7w ∨
    opc = 8w ∨ opc = 10w) ∨
  (size = 3w ∧ ¬q ∧ (opc = 0w ∨ opc = 4w ∨ opc = 8w))
Proof
  wordsLib.Cases_on_word_value `opc` >>
  simp[multi_ok_def, multi_layout_def]
QED

val multi_outcome = snd o pred_setSyntax.dest_in o dest_neg

val reduce_multi_tac =
  reduce_load_store_tac multi_outcome ``(w:word32) && 0xbf000000w = 0x0c000000w``

val close_undefined_tac = asm_simp_tac bool_ss
  [pred_setTheory.IN_SING, pairTheory.PAIR_EQ, sail2_state_monadTheory.throwS_def]

val multi_bits = map aslCompleteLib.condition_bit [22,30]
val multi_slices = map aslCompleteLib.slice_word [(10,2),(12,4)]

fun cases_in low high tac (asms,g) =
  case total aslCompleteLib.dispatch_number g of
    SOME n => if low <= n andalso n <= high then tac (asms,g) else ALL_TAC (asms,g)
  | NONE => ALL_TAC (asms,g)

val broad_multi_cases = [508,509,516,517]
val opcode_term = ``w2w ((w:word32) >>> 12) : word4``

fun multi_fields_tac (asms,g) =
  let
    val selected = aslCompleteLib.dispatch_number g
    val broad = List.exists (equal selected) broad_multi_cases
    val known = aslCompleteLib.word_facts asms
    val encodable = aslCompleteLib.word_implies known
      ``((w:word32) && 0xbf200000w = 0x0c000000w) ∧
        (word_bit 23 w ∨ (w2w (w >>> 16) : word5) = 0w)``
    val load = aslCompleteLib.word_implies known
      (if selected < 516
       then ``word_bit 22 (w:word32)`` else ``¬word_bit 22 (w:word32)``)
    val layout =
      if broad then aslCompleteLib.word_implies known
        ``¬(^opcode_term = 0w ∨ ^opcode_term = 4w ∨ ^opcode_term = 8w)``
      else
        let val opc = case selected mod 8 of 6 => ``8w:word4`` | 7 => ``8w:word4``
                    | 0 => ``4w:word4`` | 1 => ``4w:word4`` | _ => ``0w:word4``
        in aslCompleteLib.word_implies known (mk_eq (opcode_term, opc)) end
    val invalid_layout = SIMP_RULE (srw_ss()) [layout, invalid_multi_layout]
    val split_fields =
      if broad then Cases_on `word_bit 30 w` >>
        wordsLib.Cases_on_word_value `(w2w (w >>> 10) : word2)`
      else ALL_TAC
  in
    (strip_assume_tac encodable >> assume_tac load >>
     `¬multi_ok (word_bit 30 w) (w2w (w >>> 12)) (w2w (w >>> 10))` by metis_tac[] >>
     qpat_x_assum `¬multi_ok _ _ _`
       (strip_assume_tac o REWRITE_RULE [DE_MORGAN_THM] o invalid_layout) >>
     assume_tac layout >>
     split_fields >>
     simp_tac bool_ss (LET_THM :: multi_bits @ multi_slices) >>
     asm_rewrite_tac[] ) (asms,g)
  end

fun reduce_multi_body (asms,g) =
  let val rejected = List.filter
        (fn tm => is_neg tm andalso is_eq (dest_neg tm) andalso
                  aconv (lhs (dest_neg tm)) opcode_term) asms
      val reduced = aslEvalLib.exec_with (SOME 1) [] (map ASSUME rejected) (multi_outcome g)
  in PURE_ONCE_REWRITE_TAC [reduced] (asms,g) end

Theorem asl_load_store_multi_rejects:
  w && 0xbf000000w = 0x0c000000w ∧
  ¬(w && 0xbf200000w = 0x0c000000w ∧
    multi_ok (word_bit 30 w) (w2w (w >>> 12)) (w2w (w >>> 10)) ∧
    (word_bit 23 w ∨ (w2w (w >>> 16) : word5) = 0w)) ∧
  SEE_ref.read_from a.regstate = -1 ∧ asl_decode_progress res ⇒
  (res,z) ∉ DecodeA64_LoadStore pc w a
Proof
  strip_tac >>
  `res ≠ Ex (Throw (Error_Undefined ()))` by
    (strip_tac >> fs[asl_decode_progress_def, armv9_p1Theory.IsSEE_def,
                     armv9_p1Theory.IsExceptionTaken_def]) >>
  unfold_load_store_tac >>
  reduce_multi_tac >> reduce_multi_tac >> reduce_multi_tac >> reduce_multi_tac >>
  reduce_multi_tac >> reduce_multi_tac >> reduce_multi_tac >> reduce_multi_tac >>
  reduce_multi_tac >> reduce_multi_tac >> reduce_multi_tac >> reduce_multi_tac >>
  reduce_multi_tac >>
  rpt aslCompleteLib.dispatch_once >>
  close_undefined_tac >>
  cases_in 508 511 multi_fields_tac >>
  cases_in 512 515 multi_fields_tac >>
  cases_in 516 519 multi_fields_tac >>
  cases_in 520 523 multi_fields_tac >>
  cases_in 508 509 reduce_multi_body >>
  cases_in 510 511 reduce_multi_body >>
  cases_in 512 515 reduce_multi_body >>
  cases_in 516 517 reduce_multi_body >>
  cases_in 518 519 reduce_multi_body >>
  cases_in 520 523 reduce_multi_body >>
  close_undefined_tac
QED
