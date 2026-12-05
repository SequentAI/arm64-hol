Theory aslCompleteLoadStoreAtomic
Ancestors aslCompleteLoadStoreDecode aslCompleteLoadStoreFeatures
Libs aslCompleteLoadStoreLib aslCompleteLoadStoreFeaturesLib wordsLib

open aslCompleteLoadStoreLib aslCompleteLoadStoreFeaturesLib

Definition asl_load_store_atomic_pending_def:
  asl_load_store_atomic_pending (w:word32) ⇔
    w && 0x3f208c00w = 0x38200000w ∨
    w && 0x3f20fc00w = 0x38208000w ∨
    w && 0x3ffffc00w = 0x38bfc000w ∨
    w && 0xff200400w = 0xf8200400w
End

val outcome = snd o pred_setSyntax.dest_in o dest_neg

val residual = ``(w:word32) && 0x3b200000w = 0x38200000w ∧
                  ((11 >< 10) w : word2) ≠ 2w``

val reduce_atomic_tac = reduce_load_store_tac outcome residual

val active_masks =
  [(548, ``(w:word32) && 0x3f208c00w = 0x38200000w``),
   (554, ``(w:word32) && 0x3ffffc00w = 0x38bfc000w``),
   (667, ``(w:word32) && 0xff200400w = 0xf8200400w``),
   (1002, ``(w:word32) && 0x3f20fc00w = 0x38208000w``)]

fun exclude_pending_tac (lo,hi) (asms,g) =
  let val no = aslCompleteLib.dispatch_number g
  in
    if no < lo orelse no > hi then ALL_TAC (asms,g)
    else
      let val guard = List.find (can (find_term wordsSyntax.is_word_extract))
            (aslCompleteLib.word_facts asms) |> valOf
          val mask = snd (List.find (fn (last,_) => no <= last) active_masks |> valOf)
          val selected = aslCompleteLib.word_implies [guard] mask
      in qpat_x_assum `¬asl_load_store_atomic_pending w`
           (CONTR_TAC o SIMP_RULE bool_ss [asl_load_store_atomic_pending_def, selected])
           (asms,g)
      end
  end

val close_undefined_tac = asm_simp_tac bool_ss exception_simps

val feature_calls =
  [armv9_p3Theory.HaveFeatLS64_def, armv9_p4Theory.HaveFeatLS64_V_def,
   armv9_p4Theory.HaveFeatLS64_ACCDATA_def, armv9_p4Theory.HaveTHExt_def]

val absent_features = absent_feature_simps
  [``FEAT_LS64``, ``FEAT_LS64_V``, ``FEAT_LS64_ACCDATA``, ``FEAT_THE``]

val unavailable_atomic_tac = reject_unavailable_tac feature_calls absent_features

Theorem asl_load_store_atomic_rejects:
  w && 0x3b200000w = 0x38200000w ∧ ((11 >< 10) w : word2) ≠ 2w ∧
  ¬asl_load_store_atomic_pending w ∧
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧ asl_decode_progress res ⇒
  (res,z) ∉ DecodeA64_LoadStore pc w a
Proof
  strip_tac >>
  `res ≠ Ex (Throw (Error_Undefined ()))` by
    (strip_tac >> fs[asl_decode_progress_def, armv9_p1Theory.IsSEE_def,
                     armv9_p1Theory.IsExceptionTaken_def]) >>
  unfold_load_store_tac >>
  reduce_atomic_tac >> reduce_atomic_tac >> reduce_atomic_tac >> reduce_atomic_tac >>
  reduce_atomic_tac >> reduce_atomic_tac >> reduce_atomic_tac >> reduce_atomic_tac >>
  reduce_atomic_tac >> reduce_atomic_tac >> reduce_atomic_tac >> reduce_atomic_tac >>
  reduce_atomic_tac >>
  rpt aslCompleteLib.dispatch_once >>
  close_undefined_tac >>
  exclude_pending_tac (525,532) >>
  exclude_pending_tac (533,540) >>
  exclude_pending_tac (541,548) >>
  exclude_pending_tac (551,554) >>
  exclude_pending_tac (667,667) >>
  exclude_pending_tac (1000,1002) >>
  simp_tac bool_ss [LET_THM] >>
  unavailable_atomic_tac
QED
