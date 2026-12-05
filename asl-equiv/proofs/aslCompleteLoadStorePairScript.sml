Theory aslCompleteLoadStorePair
Ancestors aslCompleteLoadStoreDecode aslCompleteCommon
Libs aslCompleteLoadStoreLib aslEvalLib wordsLib

open aslCompleteLoadStoreLib

Definition asl_load_store_pair_pending_def:
  asl_load_store_pair_pending (w:word32) ⇔
    w && 0x3e000000w = 0x28000000w ∧ word_bit 23 w ∧
    ((w2w (w >>> 30) : word2) = 0w ∨
     (w2w (w >>> 30) : word2) = 2w ∨
     ((w2w (w >>> 30) : word2) = 1w ∧ word_bit 22 w)) ∧
    (¬word_bit 22 w ∨ (w2w w : word5) ≠ w2w (w >>> 10)) ∧
    (w2w (w >>> 5) : word5) ≠ 31w ∧
    ((w2w (w >>> 5) : word5) = w2w w ∨
     (w2w (w >>> 5) : word5) = w2w (w >>> 10))
End

Triviality pair_reject_fields:
  w && 0x3a000000w = 0x28000000w ∧
  (word_bit 26 w ∨ (w2w (w >>> 30) : word2) ≠ 1w ∨
   (word_bit 22 w ∧ (word_bit 23 w ∨ word_bit 24 w))) ∧
  ¬asl_load_store_pair_pending w ∧
  ¬pair_ok (word_bit 26 w) (w2w (w >>> 30)) (word_bit 22 w)
    (if word_bit 24 w then if word_bit 23 w then PreIndex else Offset
     else if word_bit 23 w then PostIndex else NonTemporal)
    (w2w w) (w2w (w >>> 10)) (w2w (w >>> 5)) ⇒
  (w2w (w >>> 30) : word2) = 3w ∨
  (word_bit 22 w ∧ (w2w w : word5) = w2w (w >>> 10))
Proof
  Cases_on `word_bit 24 w` >> Cases_on `word_bit 23 w` >>
  simp[asl_load_store_pair_pending_def, pair_ok_def, writeback_ok_def,
       writes_back_def] >>
  ASM_REWRITE_TAC [] >>
  blastLib.BBLAST_TAC
QED

val pair_slices = map aslCompleteLib.slice_word [(0,5),(5,5),(10,5),(30,2)]

fun assume_word tm (asms,g) =
  assume_tac (aslCompleteLib.word_implies (aslCompleteLib.word_facts asms) tm) (asms,g)

val reject_outcome = snd o pred_setSyntax.dest_in o dest_neg

val reduce_pairs_tac =
  reduce_load_store_tac reject_outcome ``((29 >< 28) (w:word32) : word2) = 2w``

val no_progress_simps =
  [asl_decode_progress_def, armv9_p1Theory.IsSEE_def, armv9_p1Theory.IsExceptionTaken_def,
   sail2_state_monadTheory.throwS_def]

val close_undefined_tac = asm_simp_tac bool_ss
  [pred_setTheory.IN_SING, pairTheory.PAIR_EQ, sail2_state_monadTheory.throwS_def]

fun apply_to_cases numbers tac (asms,g) =
  if List.exists (equal (total aslCompleteLib.dispatch_number g) o SOME) numbers
  then tac (asms,g) else ALL_TAC (asms,g)

val pair_loads = [599,601,603,604,605,609,610,611,612,613,614]
val pair_simd = [601,602,603,604,605,606,607,608]
val pair_general_loads = [599,609,610,611,612,613,614]
val pair_general_stores = [600,615,616,617]
val pairs = pair_simd @ pair_general_loads @ pair_general_stores
val pair_tag = [979,980,981]
val pair_writeback_loads = [609,610,612,613]

val wb_overlap =
  ``((&w2n (w2w ((w:word32) >>> 10) : word5):int) =
      &w2n (w2w (w >>> 5) : word5)) ∧
      (&w2n (w2w (w >>> 5) : word5) : int) ≠ 31``

val l_bit = aslCompleteLib.condition_bit 22

fun reduce_pair_body (asms,g) =
  let val overlap = map ASSUME
        (List.filter (fn tm => aconv wb_overlap tm orelse aconv (mk_neg wb_overlap) tm) asms)
      val reduced = aslEvalLib.exec_with (SOME 1) [] overlap (reject_outcome g)
  in PURE_ONCE_REWRITE_TAC [reduced] (asms,g) end

fun prepare_selected_full (asms,g) =
  let val prepared = rand (reject_outcome g)
      val preservation = PART_MATCH (rand o snd o dest_imp) full_write_see prepared
  in drule_then assume_tac preservation (asms,g) end

Triviality mte_unavailable:
  arm64_asl_full a ⇒ HaveMTEExt () a = {(Value F,a)}
Proof
  strip_tac >>
  aslEvalLib.EXEC_LHS_STEP_TAC >>
  fs[arm64_asl_full_def, armv9_typesTheory.FeatureImpl_ref_def] >>
  simp[aslLemmasTheory.asl_features_v94_eq] >>
  EVAL_TAC
QED

val tag_decoders =
  [armv9_p31Theory.decode_stgp_aarch64_instrs_integer_tags_mcsettaganddatapairpost_def,
   armv9_p31Theory.decode_stgp_aarch64_instrs_integer_tags_mcsettaganddatapairpre_def,
   armv9_p31Theory.decode_stgp_aarch64_instrs_integer_tags_mcsettaganddatapair_def]

val tag_simps =
  [LET_THM, mte_unavailable, sail2_concurrency_interfaceTheory.bind_def,
   sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def,
   sail2_state_monadTheory.state_result_case_def, pairTheory.UNCURRY,
   pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY,
   pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY]

fun pair_reject_tac (asms,g) =
  let
    val is_load = List.exists (equal (aslCompleteLib.dispatch_number g)) pair_loads
    val load = if is_load then ``word_bit 22 (w:word32)``
               else ``¬word_bit 22 (w:word32)``
    val guarantees = if List.exists (equal (aslCompleteLib.dispatch_number g)) pair_simd
      then []
      else [``(w2w ((w:word32) >>> 30) : word2) ≠ 3w``]
  in
    (assume_word load >>
     EVERY (map assume_word guarantees) >>
     assume_word ``(w:word32) && 0x3a000000w = 0x28000000w`` >>
     assume_word ``
       (word_bit 26 w ∨ (w2w (w >>> 30) : word2) ≠ 1w ∨
        (word_bit 22 (w:word32) ∧ (word_bit 23 w ∨ word_bit 24 w)))`` >>
     drule_all_then strip_assume_tac pair_reject_fields >>
     simp_tac bool_ss (l_bit :: LET_THM :: wordsTheory.SHIFT_ZERO :: pair_slices) >>
     fs[]) (asms,g)
  end

Theorem asl_load_store_pair_rejects:
  ((29 >< 28) w : word2) = 2w ∧ word_bit 27 w ∧ ¬word_bit 25 w ∧
  ¬asl_load_store_pair_pending w ∧
  ¬pair_ok (word_bit 26 w) (w2w (w >>> 30)) (word_bit 22 w)
    (if word_bit 24 w then if word_bit 23 w then PreIndex else Offset
     else if word_bit 23 w then PostIndex else NonTemporal)
    (w2w w) (w2w (w >>> 10)) (w2w (w >>> 5)) ∧
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧ asl_decode_progress res ⇒
  (res,z) ∉ DecodeA64_LoadStore pc w a
Proof
  strip_tac >>
  `res ≠ Ex (Throw (Error_Undefined ()))` by
    (strip_tac >> fs no_progress_simps) >>
  unfold_load_store_tac >>
  reduce_pairs_tac >> reduce_pairs_tac >> reduce_pairs_tac >> reduce_pairs_tac >>
  reduce_pairs_tac >> reduce_pairs_tac >> reduce_pairs_tac >> reduce_pairs_tac >>
  reduce_pairs_tac >> reduce_pairs_tac >> reduce_pairs_tac >> reduce_pairs_tac >>
  reduce_pairs_tac >>
  rpt aslCompleteLib.dispatch_once >>
  close_undefined_tac >>
  apply_to_cases pair_simd pair_reject_tac >>
  apply_to_cases pair_general_loads pair_reject_tac >>
  apply_to_cases pair_general_stores pair_reject_tac >>
  apply_to_cases pairs (wordsLib.Cases_on_word_value
    `(w2w (w >>> 30) : word2)`) >>
  fs[] >>
  apply_to_cases pair_writeback_loads (ASM_CASES_TAC wb_overlap) >>
  apply_to_cases pair_simd reduce_pair_body >>
  apply_to_cases pair_general_stores reduce_pair_body >>
  apply_to_cases [599,611,614] reduce_pair_body >>
  apply_to_cases [609,610] reduce_pair_body >>
  apply_to_cases [612,613] reduce_pair_body >>
  close_undefined_tac >>
  apply_to_cases pair_tag prepare_selected_full >>
  apply_to_cases pair_tag (asm_simp_tac bool_ss (tag_decoders @ tag_simps)) >>
  apply_to_cases pair_tag reduce_pair_body >>
  close_undefined_tac
QED
