Theory aslCompleteLoadStoreOrdered
Ancestors aslCompleteLoadStoreDecode aslCompleteLoadStoreFeatures
Libs aslCompleteLoadStoreLib aslCompleteLoadStoreFeaturesLib aslEvalLib wordsLib

open aslCompleteLoadStoreLib aslCompleteLoadStoreFeaturesLib

Definition asl_load_store_ordered_pending_def:
  asl_load_store_ordered_pending (w:word32) ⇔
    (w && 0x3f200c00w = 0x19000000w ∧
      (¬word_bit 31 w ∨ ¬word_bit 23 w ∨ (¬word_bit 30 w ∧ ¬word_bit 22 w))) ∨
    (w && 0x3f200c00w = 0x1d000800w ∧
      (¬word_bit 23 w ∨ (w2w (w >>> 30) : word2) = 0w)) ∨
    w && 0xbffffc00w = 0x99c00800w ∨ w && 0xbffffc00w = 0x99800800w ∨
    (w && 0xbfe0ec00w = 0x99400800w ∧ (w2w w : word5) ≠ w2w (w >>> 16)) ∨
    w && 0xbfe0ec00w = 0x99000800w ∨
    w && 0xbffffc00w = 0x0d418400w ∨ w && 0xbffffc00w = 0x0d018400w
End

val ordered_subgroup = ``(w:word32) && 0x3b000000w = 0x19000000w ∧
                          w && 0x3b200c00w ≠ 0x19000400w``

val reduce_ordered_tac = reduce_load_store_tac result_set ordered_subgroup

val pending = ``asl_load_store_ordered_pending (w:word32)``
val pending_fields = rhs (concl (REWR_CONV asl_load_store_ordered_pending_def pending))

fun exclude_ordered_tac (lo,hi) (asms,g) =
  let val no = aslCompleteLib.dispatch_number g
  in
    if no < lo orelse no > hi then ALL_TAC (asms,g)
    else
      let val guard = List.find (can (find_term wordsSyntax.is_word_extract))
            (aslCompleteLib.word_facts asms) |> valOf
          val selected = aslCompleteLib.word_implies [guard] pending_fields
          val included = EQ_MP (SYM (REWR_CONV asl_load_store_ordered_pending_def pending)) selected
      in qpat_x_assum `¬asl_load_store_ordered_pending w`
           (fn th => CONTR_TAC (MP (NOT_ELIM th) included)) (asms,g)
      end
  end

val feature_defs =
  [armv9_p2Theory.HaveGCS_def, armv9_p2Theory.HaveMTEExt_def,
   armv9_p3Theory.HaveMTE2Ext_def, armv9_p4Theory.HaveTHExt_def,
   armv9_p4Theory.HaveLSE128_def, armv9_p4Theory.Have128BitDescriptorExt_def]

val absent_features = absent_feature_simps
  [``FEAT_GCS``, ``FEAT_MTE``, ``FEAT_MTE2``, ``FEAT_THE``, ``FEAT_LSE128``, ``FEAT_D128``]

fun reject_ordered_extension_tac (lo,hi) (asms,g) =
  let val no = aslCompleteLib.dispatch_number g
  in
    if no < lo orelse no > hi then ALL_TAC (asms,g)
    else reject_unavailable_tac feature_defs absent_features (asms,g)
  end

fun assume_word tm (asms,g) =
  assume_tac (aslCompleteLib.word_implies (aslCompleteLib.word_facts asms) tm) (asms,g)

val close_undefined_tac = asm_simp_tac bool_ss exception_simps

fun select_ordered_fields (asms,g) =
  if aslCompleteLib.dispatch_number g = 598 then
    (assume_word ``(w:word32) && 0xbfe0ec00w = 0x99400800w`` >>
     `(w2w w : word5) = w2w (w >>> 16)` by fs[asl_load_store_ordered_pending_def] >>
     assume_word ``word_bit 22 (w:word32)`` >>
     assume_word ``word_bit 31 (w:word32)`` >>
     Cases_on `word_bit 12 w` >>
     (assume_word ``(w2w ((w:word32) >>> 12) : word4) = 1w`` ORELSE
      assume_word ``(w2w ((w:word32) >>> 12) : word4) = 0w``) >>
     Cases_on `word_bit 30 w` >>
     (assume_word ``(w2w ((w:word32) >>> 30) : word2) = 3w`` ORELSE
      assume_word ``(w2w ((w:word32) >>> 30) : word2) = 2w``)) (asms,g)
  else
    (assume_word ``(w:word32) && 0x3f200c00w = 0x1d000800w`` >>
     `word_bit 23 w ∧ (w2w (w >>> 30) : word2) ≠ 0w` by
       fs[asl_load_store_ordered_pending_def] >>
     (assume_word ``(w2w ((w:word32) >>> 22) : word2) = 3w`` ORELSE
      assume_word ``(w2w ((w:word32) >>> 22) : word2) = 2w``) >>
     wordsLib.Cases_on_word_value `(w2w (w >>> 30) : word2)` >>
     fs[]) (asms,g)

val execute_step = aslEvalLib.exec_step_tac result_set

val wb_overlap =
  ``(((&w2n (w2w ((w:word32) >>> 16) : word5):int) =
       &w2n (w2w (w >>> 5) : word5)) ∧
      (&w2n (w2w (w >>> 5) : word5) : int) ≠ 31)``

fun execute_overlap (asms,g) =
  let val facts = map ASSUME
        (List.filter (fn tm => aconv wb_overlap tm orelse aconv (mk_neg wb_overlap) tm) asms)
      val reduced = aslEvalLib.exec_with (SOME 1) [] facts (result_set g)
  in PURE_ONCE_REWRITE_TAC [reduced] (asms,g) end

Theorem asl_load_store_ordered_rejects:
  w && 0x3b000000w = 0x19000000w ∧ w && 0x3b200c00w ≠ 0x19000400w ∧
  ¬asl_load_store_ordered_pending w ∧
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧ asl_decode_progress res ⇒
  (res,z) ∉ DecodeA64_LoadStore pc w a
Proof
  strip_tac >>
  `res ≠ Ex (Throw (Error_Undefined ()))` by
    (strip_tac >> fs[asl_decode_progress_def, armv9_p1Theory.IsSEE_def,
                     armv9_p1Theory.IsExceptionTaken_def]) >>
  unfold_load_store_tac >>
  reduce_ordered_tac >> reduce_ordered_tac >> reduce_ordered_tac >> reduce_ordered_tac >>
  reduce_ordered_tac >> reduce_ordered_tac >> reduce_ordered_tac >> reduce_ordered_tac >>
  reduce_ordered_tac >> reduce_ordered_tac >> reduce_ordered_tac >> reduce_ordered_tac >>
  reduce_ordered_tac >>
  rpt aslCompleteLib.dispatch_once >>
  asm_simp_tac bool_ss exception_simps >>
  exclude_ordered_tac (552,552) >>
  exclude_ordered_tac (555,558) >>
  exclude_ordered_tac (559,563) >>
  exclude_ordered_tac (576,576) >>
  exclude_ordered_tac (982,982) >>
  simp_tac bool_ss [LET_THM] >>
  reject_ordered_extension_tac (475,476) >>
  reject_ordered_extension_tac (595,597) >>
  reject_ordered_extension_tac (668,668) >>
  reject_ordered_extension_tac (720,727) >>
  reject_ordered_extension_tac (728,735) >>
  reject_ordered_extension_tac (969,978) >>
  reject_ordered_extension_tac (983,989) >>
  reject_ordered_extension_tac (1003,1003) >>
  select_ordered_fields >>
  asm_simp_tac bool_ss
    (wordsTheory.SHIFT_ZERO :: aslCompleteLib.condition_bit 22 ::
      map aslCompleteLib.slice_word [(0,5),(5,5),(12,4),(16,5),(22,2),(30,2)]) >>
  execute_step >> close_undefined_tac >>
  execute_step >> close_undefined_tac >>
  execute_step >> close_undefined_tac >>
  asm_simp_tac bool_ss [EVAL ``MemOp_LOAD = MemOp_STORE``] >>
  ASM_CASES_TAC wb_overlap >>
  execute_overlap >> close_undefined_tac >>
  execute_overlap >> close_undefined_tac >>
  execute_overlap >> close_undefined_tac >>
  execute_overlap >> close_undefined_tac >>
  execute_overlap >> close_undefined_tac
QED
