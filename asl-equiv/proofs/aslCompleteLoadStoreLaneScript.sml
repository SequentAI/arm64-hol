Theory aslCompleteLoadStoreLane
Ancestors aslCompleteLoadStoreDecode aslCompleteCommon
Libs aslCompleteLoadStoreLib aslEvalLib wordsLib

open aslCompleteLoadStoreLib

Triviality invalid_lane_layout:
  ¬lane_ok load (opc:word3) s size ⇔
  ((opc = 2w ∨ opc = 3w) ∧ (size = 1w ∨ size = 3w)) ∨
  ((opc = 4w ∨ opc = 5w) ∧ (size = 2w ∨ size = 3w ∨ size = 1w ∧ s)) ∨
  ((opc = 6w ∨ opc = 7w) ∧ (¬load ∨ s))
Proof
  wordsLib.Cases_on_word_value `opc` >>
  wordsLib.Cases_on_word_value `size` >>
  simp[lane_ok_def, LET_THM]
QED

val lane_outcome = snd o pred_setSyntax.dest_in o dest_neg

val reduce_lane_tac =
  reduce_load_store_tac lane_outcome ``(w:word32) && 0xbf000000w = 0x0d000000w``

val close_undefined_tac = asm_simp_tac bool_ss
  [pred_setTheory.IN_SING, pairTheory.PAIR_EQ, sail2_state_monadTheory.throwS_def]

val lane_bits = map aslCompleteLib.condition_bit [12,22,30]
val lane_slices = map aslCompleteLib.slice_word [(10,2),(13,3)]
val opc_term = ``(w2w ((w:word32) >>> 13) : word3)``
val invalid_opcs = map (fn n =>
  wordsSyntax.mk_n2w (numSyntax.term_of_int n, fcpSyntax.mk_int_numeric_type 3))
  [2,3,4,5,6,7]

fun cases_in low high tac (asms,g) =
  case total aslCompleteLib.dispatch_number g of
    SOME n => if low <= n andalso n <= high then tac (asms,g) else ALL_TAC (asms,g)
  | NONE => ALL_TAC (asms,g)

fun ordered_lane_tac (asms,g) =
  let
    val encoding = if aslCompleteLib.dispatch_number g = 549
      then ``(w:word32) && 0xbffffc00w = 0x0d418400w``
      else ``(w:word32) && 0xbffffc00w = 0x0d018400w``
    val guard = aslCompleteLib.word_implies (aslCompleteLib.word_facts asms) encoding
  in CONTR_TAC (MP (NOT_ELIM (ASSUME (mk_neg encoding))) guard) (asms,g) end

fun lane_fields_tac (asms,g) =
  let
    val known = aslCompleteLib.word_facts asms
    val indexed = aslCompleteLib.word_implies known
      ``word_bit 23 (w:word32) ∨ (w2w (w >>> 16) : word5) = 0w``
    val load = aslCompleteLib.word_implies known
      (if aslCompleteLib.dispatch_number g < 500
       then ``word_bit 22 (w:word32)`` else ``¬word_bit 22 (w:word32)``)
    val fixed = List.mapPartial (total (aslCompleteLib.word_truth known))
        (``word_bit 12 (w:word32)`` :: map (fn n => mk_eq (opc_term,n)) invalid_opcs)
    val simplify = SIMP_RULE bool_ss (invalid_lane_layout :: load :: fixed)
  in
    (assume_tac indexed >> assume_tac load >>
     `¬lane_ok (word_bit 22 w) (w2w (w >>> 13)) (word_bit 12 w) (w2w (w >>> 10))` by
       metis_tac[] >>
     qpat_x_assum `¬lane_ok _ _ _ _` (strip_assume_tac o simplify) >>
     simp_tac bool_ss (LET_THM :: lane_bits @ lane_slices @ fixed) >>
     asm_rewrite_tac[]) (asms,g)
  end

fun close_lane_body (asms,g) =
  (PURE_ONCE_REWRITE_TAC [aslEvalLib.EXEC (lane_outcome g)] >> close_undefined_tac) (asms,g)

fun lane_decode_cases (asms,g) =
  let val size_known =
        List.exists (can (match_term ``(w2w ((w:word32) >>> 10) : word2) = s``)) asms
      val size_cases = if size_known then ALL_TAC else
        wordsLib.Cases_on_word_value `(w2w (w >>> 10) : word2)`
  in
    (Cases_on `word_bit 30 w` >> size_cases >> asm_rewrite_tac[]) (asms,g)
  end

Theorem asl_load_store_lane_rejects:
  w && 0xbf000000w = 0x0d000000w ∧
  w && 0xbffffc00w ≠ 0x0d418400w ∧ w && 0xbffffc00w ≠ 0x0d018400w ∧
  ¬(lane_ok (word_bit 22 w) (w2w (w >>> 13)) (word_bit 12 w) (w2w (w >>> 10)) ∧
    (word_bit 23 w ∨ (w2w (w >>> 16) : word5) = 0w)) ∧
  SEE_ref.read_from a.regstate = -1 ∧ asl_decode_progress res ⇒
  (res,z) ∉ DecodeA64_LoadStore pc w a
Proof
  strip_tac >>
  `res ≠ Ex (Throw (Error_Undefined ()))` by
    (strip_tac >> fs[asl_decode_progress_def, armv9_p1Theory.IsSEE_def,
                     armv9_p1Theory.IsExceptionTaken_def]) >>
  unfold_load_store_tac >>
  reduce_lane_tac >> reduce_lane_tac >> reduce_lane_tac >> reduce_lane_tac >>
  reduce_lane_tac >> reduce_lane_tac >> reduce_lane_tac >> reduce_lane_tac >>
  reduce_lane_tac >> reduce_lane_tac >> reduce_lane_tac >> reduce_lane_tac >>
  reduce_lane_tac >>
  rpt aslCompleteLib.dispatch_once >>
  close_undefined_tac >>
  cases_in 549 550 ordered_lane_tac >>
  cases_in 484 485 lane_fields_tac >>
  cases_in 486 487 lane_fields_tac >>
  cases_in 488 489 lane_fields_tac >>
  cases_in 490 491 lane_fields_tac >>
  cases_in 492 493 lane_fields_tac >>
  cases_in 494 495 lane_fields_tac >>
  cases_in 496 497 lane_fields_tac >>
  cases_in 498 499 lane_fields_tac >>
  cases_in 500 501 lane_fields_tac >>
  cases_in 502 503 lane_fields_tac >>
  cases_in 504 505 lane_fields_tac >>
  cases_in 506 507 lane_fields_tac >>
  cases_in 484 491 lane_decode_cases >>
  cases_in 492 499 lane_decode_cases >>
  cases_in 500 507 lane_decode_cases >>
  cases_in 484 485 close_lane_body >>
  cases_in 486 487 close_lane_body >>
  cases_in 488 489 close_lane_body >>
  cases_in 490 491 close_lane_body >>
  cases_in 492 493 close_lane_body >>
  cases_in 494 495 close_lane_body >>
  cases_in 496 497 close_lane_body >>
  cases_in 498 499 close_lane_body >>
  cases_in 500 501 close_lane_body >>
  cases_in 502 503 close_lane_body >>
  cases_in 504 505 close_lane_body >>
  cases_in 506 507 close_lane_body
QED
