Theory aslCompleteFpsimdCrypto
Ancestors aslCompleteCommon arm64Isa
Libs aslCompleteFpsimdLib aslCompleteLib wordsLib

open aslCompleteFpsimdLib

val encode_mask = ``(w:word32) && 0x8f200c00w = 0x0e200800w ∧
  w && 0x001e0000w ≠ 0w ∧ w && 0x001e0000w ≠ 0x00100000w ∧
  w && 0x001e0000w ≠ 0x00180000w``

val reduce_crypto = reduce_fpsimd encode_mask

fun reject_crypto (asms,g) =
  let
    val known = aslCompleteLib.word_facts asms
    val exclude = List.find (can (match_term ``¬((w:word32) && 0xfffffc00w ∈ _) ``)) asms
      |> valOf |> ASSUME
    val no_crypto = PURE_REWRITE_RULE [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY] exclude
    val contradiction = aslCompleteLib.word_implies known (mk_neg (concl no_crypto))
  in CONTR_TAC (MP (NOT_ELIM contradiction) no_crypto) (asms,g) end

Theorem asl_fpsimd_crypto_rejects:
  w && 0x8f200c00w = 0x0e200800w ∧ w && 0x50000000w ≠ 0x10000000w ∧
  w && 0x001e0000w ≠ 0w ∧ w && 0x001e0000w ≠ 0x00100000w ∧
  w && 0x001e0000w ≠ 0x00180000w ∧
  w && 0xfffffc00w ∉
    {0x4e284800w; 0x4e285800w; 0x4e286800w; 0x4e287800w;
     0x5e280800w; 0x5e281800w; 0x5e282800w} ∧
  SEE_ref.read_from a.regstate = -1 ∧ asl_decode_progress res ⇒
  (res,z) ∉ DecodeA64_DataProcFPSIMD pc w a
Proof
  strip_tac >>
  drule_then assume_tac undefined_not_progress >>
  unfold_fpsimd >>
  reduce_crypto >> reduce_crypto >> reduce_crypto >> reduce_crypto >>
  reduce_crypto >> reduce_crypto >> reduce_crypto >> reduce_crypto >>
  reduce_crypto >> reduce_crypto >> reduce_crypto >> reduce_crypto >>
  reduce_crypto >> reduce_crypto >> reduce_crypto >> reduce_crypto >>
  reduce_crypto >> reduce_crypto >> reduce_crypto >> reduce_crypto >>
  reduce_crypto >> reduce_crypto >> reduce_crypto >> reduce_crypto >>
  rpt split_fpsimd >>
  close_undefined >>
  reject_crypto
QED
