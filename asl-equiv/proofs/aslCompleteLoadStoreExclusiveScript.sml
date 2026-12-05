Theory aslCompleteLoadStoreExclusive
Ancestors aslCompleteLoadStoreDecode aslCompleteCommon
Libs aslCompleteLoadStoreLib aslEvalLib wordsLib

open aslCompleteLoadStoreLib

Definition asl_load_store_exclusive_pending_def:
  asl_load_store_exclusive_pending (w:word32) ⇔
    w && 0x3fa07c00w = 0x08a07c00w ∨
    (w && 0xbfa07c00w = 0x08207c00w ∧ ¬word_bit 0 w ∧ ¬word_bit 16 w) ∨
    w && 0x3fbf7c00w = 0x089f7c00w ∨
    w && 0x3fff7c00w = 0x085f7c00w ∨
    w && 0x3fe07c00w = 0x08007c00w ∨
    (w && 0xbfff0000w = 0x887f0000w ∧
      (w2w w : word5) ≠ w2w (w >>> 10)) ∨
    w && 0xbfe00000w = 0x88200000w
End

val outcome = snd o pred_setSyntax.dest_in o dest_neg

val reduce_exclusive_tac =
  reduce_load_store_tac outcome ``(w:word32) && 0x3e000000w = 0x08000000w``

val exceptional_encodings = [116,579,580]

val exclusive_masks =
  [(115, ``(w:word32) && 0x3fa07c00w = 0x08a07c00w``),
   (578, ``(w:word32) && 0x3fbf7c00w = 0x089f7c00w``),
   (582, ``(w:word32) && 0xbfe00000w = 0x88200000w``),
   (588, ``(w:word32) && 0x3fff7c00w = 0x085f7c00w``),
   (594, ``(w:word32) && 0x3fe07c00w = 0x08007c00w``)]

fun exclusive_case_tac (lo,hi) (asms,g) =
  let val no = aslCompleteLib.dispatch_number g
  in
    if no < lo orelse no > hi orelse mem no exceptional_encodings then ALL_TAC (asms,g)
    else
      let val guard = List.find (can (find_term wordsSyntax.is_word_extract))
            (aslCompleteLib.word_facts asms) |> valOf
          val mask = snd (List.find (fn (last,_) => no <= last) exclusive_masks |> valOf)
          val selected = aslCompleteLib.word_implies [guard] mask
      in qpat_x_assum `¬asl_load_store_exclusive_pending w`
           (CONTR_TAC o SIMP_RULE bool_ss [asl_load_store_exclusive_pending_def, selected])
           (asms,g)
      end
  end

fun exclusive_field_tac (asms,g) =
  let val no = aslCompleteLib.dispatch_number g
      val (mask,invalid) =
        if no = 116 then
          (``(w:word32) && 0xbfa07c00w = 0x08207c00w``,
           ``word_bit 0 (w:word32) ∨ word_bit 16 w``)
        else
          (``(w:word32) && 0xbfff0000w = 0x887f0000w``,
           ``(w2w (w:word32) : word5) = w2w (w >>> 10)``)
      val known = aslCompleteLib.word_implies (aslCompleteLib.word_facts asms) mask
      val pair_fields =
        ``(w:word32) ' 16 ∧ w ' 17 ∧ w ' 18 ∧ w ' 19 ∧ w ' 20 ∧ word_bit 22 w``
      val add_fields = if no = 116 then ALL_TAC else
        STRIP_ASSUME_TAC (PROVE_HYP known (aslCompleteLib.word_implies [mask] pair_fields))
  in
    (assume_tac known >>
     `^invalid` by fs[asl_load_store_exclusive_pending_def] >>
     add_fields >>
     Cases_on `word_bit 30 w`) (asms,g)
  end

val reject_simps =
  [asl_decode_progress_def, armv9_p1Theory.IsSEE_def, armv9_p1Theory.IsExceptionTaken_def]

val close_undefined_tac = asm_simp_tac bool_ss
  [pred_setTheory.IN_SING, pairTheory.PAIR_EQ, sail2_state_monadTheory.throwS_def]

val execute_step = aslEvalLib.exec_step_tac outcome

Triviality one_bit_word:
  ((n2w (l2n 2 (bitify [] [b])) : word1) = 1w ⇔ b) ∧
  ((n2w (l2n 2 (bitify [] [b])) : word1) = 0w ⇔ ¬b)
Proof
  Cases_on `b` >> EVAL_TAC
QED

Triviality low_register_bit:
  ((w2w w : word5) ' 0 ⇔ word_bit 0 (w:word32)) ∧
  ((w2w (w >>> 16) : word5) ' 0 ⇔ word_bit 16 w)
Proof
  blastLib.BBLAST_TAC
QED

Triviality register_odd:
  (vec_of_bits [access_vec_dec (w:word5) 0] : word1) = 1w ⇔ w ' 0
Proof
  mp_tac (INST_TYPE [alpha |-> ``:5``] aslLemmasTheory.vec_of_bits_at
          |> INST [``k:num`` |-> ``0:num``]) >>
  simp[wordsTheory.word_bit_def]
QED

val close_odd_tac = asm_simp_tac bool_ss
  [one_bit_word, low_register_bit, register_odd, wordsTheory.SHIFT_ZERO,
   sail2_state_monadTheory.throwS_def, sail2_state_monadTheory.returnS_def,
   sail2_state_monadTheory.state_result_case_def, pairTheory.pair_case_def, pairTheory.UNCURRY,
   pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY,
   pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY, pred_setTheory.UNION_EMPTY,
   pred_setTheory.IN_SING, pairTheory.PAIR_EQ]

Theorem asl_load_store_exclusive_rejects:
  w && 0x3e000000w = 0x08000000w ∧ ¬asl_load_store_exclusive_pending w ∧
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧ asl_decode_progress res ⇒
  (res,z) ∉ DecodeA64_LoadStore pc w a
Proof
  strip_tac >>
  `res ≠ Ex (Throw (Error_Undefined ())) ∧
   res ≠ Ex (Throw (Error_ConstrainedUnpredictable ()))` by
    (conj_tac >> strip_tac >> fs reject_simps) >>
  unfold_load_store_tac >>
  reduce_exclusive_tac >> reduce_exclusive_tac >> reduce_exclusive_tac >> reduce_exclusive_tac >>
  reduce_exclusive_tac >> reduce_exclusive_tac >> reduce_exclusive_tac >> reduce_exclusive_tac >>
  reduce_exclusive_tac >> reduce_exclusive_tac >> reduce_exclusive_tac >> reduce_exclusive_tac >>
  reduce_exclusive_tac >>
  rpt aslCompleteLib.dispatch_once >>
  close_undefined_tac >>
  exclusive_case_tac (113,115) >>
  exclusive_case_tac (566,572) >>
  exclusive_case_tac (573,578) >>
  exclusive_case_tac (581,587) >>
  exclusive_case_tac (588,594) >>
  exclusive_field_tac >>
  simp_tac bool_ss
    (LET_THM :: aslCompleteLib.condition_bit 30 :: aslCompleteLib.condition_bit 22 ::
     map aslCompleteLib.slice_word [(0,5),(10,5),(16,5)]) >|
  [
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    Cases_on `word_bit 16 w` >> close_odd_tac,
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    Cases_on `word_bit 16 w` >> close_odd_tac,
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    close_odd_tac,
    execute_step >> execute_step >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    close_odd_tac,
    execute_step >> close_odd_tac >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    close_undefined_tac,
    execute_step >> close_odd_tac >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    close_undefined_tac,
    execute_step >> close_odd_tac >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    close_undefined_tac,
    execute_step >> close_odd_tac >> execute_step >> execute_step >>
    execute_step >> execute_step >> execute_step >> execute_step >>
    close_undefined_tac
  ]
QED
