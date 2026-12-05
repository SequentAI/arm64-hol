Theory aslCompleteFpsimdReserved
Ancestors aslCompleteCommon
Libs aslCompleteFpsimdLib aslCompleteLib

open aslCompleteFpsimdLib aslCompleteLib

val reserved =
  ``(w:word32) && 0xbff8fc00w ∈
    {0x2f00fc00w; 0x0f008c00w; 0x0f009c00w; 0x2f009c00w; 0x2f008c00w}``

val retry_no = ``if (w:word32) && 0xbff8fc00w = 0x2f00fc00w then (341:int)
  else if w && 0xbff8fc00w = 0x0f008c00w then 744
  else if w && 0xbff8fc00w = 0x0f009c00w then 920
  else if w && 0xbff8fc00w = 0x2f009c00w then 924 else 928``

val reserved_cases = simp_tac bool_ss [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY]

fun reduce_retry (asms,g) =
  let val mask = ``(w:word32) && 0xbff8fc00w``
      val pattern = List.find (fn tm => is_eq tm andalso aconv (lhs tm) mask) asms |> valOf
  in reduce_dispatch_tac 6 match_dispatch_clause (K ALL_CONV) result_set pattern (asms,g) end

Theorem reject_reserved_retry:
  ^reserved ∧ SEE_ref.read_from a.regstate = ^retry_no ∧ asl_decode_progress res ⇒
  (res,z) ∉ DecodeA64_DataProcFPSIMD pc w a
Proof
  reserved_cases >> strip_tac >>
  qpat_x_assum `SEE_ref.read_from a.regstate = ^retry_no` mp_tac >>
  asm_simp_tac (srw_ss()) [] >> strip_tac >>
  drule_then assume_tac undefined_not_progress >>
  unfold_fpsimd >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  reduce_retry >> reduce_retry >> reduce_retry >> reduce_retry >>
  rpt split_fpsimd >>
  close_undefined
QED
