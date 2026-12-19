Theory aslFpConvertDecode
Ancestors aslCompleteCommon armv9_p31
Libs aslCompleteLib aslEvalLib wordsLib

open aslCompleteLib

val scvtf = ``(w:word32) && 0x7ffffc00w = 0x1e620000w``
val ucvtf = ``(w:word32) && 0x7ffffc00w = 0x1e630000w``
fun reduce domain = reduce_dispatch_tac 12 match_dispatch_clause (K ALL_CONV) lhs domain
val reduce_scvtf = reduce scvtf
val reduce_ucvtf = reduce ucvtf

Theorem asl_decode_scvtf:
  ^scvtf ∧ SEE_ref.read_from a.regstate = -1 ⇒
  DecodeA64_DataProcFPSIMD pc w a =
    decode_scvtf_float_int_aarch64_instrs_float_convert_int
      (slice w 0 5) (slice w 5 5) (slice w 16 3) (slice w 19 2)
      (slice w 22 2) (slice w 31 1) (a with regstate := SEE_ref.write_to 296 a.regstate)
Proof
  strip_tac >>
  PURE_ONCE_REWRITE_TAC [armv9_p31Theory.DecodeA64_DataProcFPSIMD_def] >>
  reduce_scvtf >> reduce_scvtf >> reduce_scvtf >> reduce_scvtf >>
  reduce_scvtf >> reduce_scvtf >> reduce_scvtf >> reduce_scvtf >>
  reduce_scvtf >> reduce_scvtf >> reduce_scvtf >> reduce_scvtf >>
  reduce_scvtf >> reduce_scvtf >> reduce_scvtf >> reduce_scvtf >>
  reduce_scvtf >> reduce_scvtf >> reduce_scvtf >> reduce_scvtf >>
  reduce_scvtf >> reduce_scvtf >> reduce_scvtf >> reduce_scvtf >>
  reduce_scvtf >> reduce_scvtf >>
  resolve_see_tests >>
  simp_tac bool_ss [LET_THM]
QED

Theorem asl_decode_ucvtf:
  ^ucvtf ∧ SEE_ref.read_from a.regstate = -1 ⇒
  DecodeA64_DataProcFPSIMD pc w a =
    decode_ucvtf_float_int_aarch64_instrs_float_convert_int
      (slice w 0 5) (slice w 5 5) (slice w 16 3) (slice w 19 2)
      (slice w 22 2) (slice w 31 1) (a with regstate := SEE_ref.write_to 297 a.regstate)
Proof
  strip_tac >>
  PURE_ONCE_REWRITE_TAC [armv9_p31Theory.DecodeA64_DataProcFPSIMD_def] >>
  reduce_ucvtf >> reduce_ucvtf >> reduce_ucvtf >> reduce_ucvtf >>
  reduce_ucvtf >> reduce_ucvtf >> reduce_ucvtf >> reduce_ucvtf >>
  reduce_ucvtf >> reduce_ucvtf >> reduce_ucvtf >> reduce_ucvtf >>
  reduce_ucvtf >> reduce_ucvtf >> reduce_ucvtf >> reduce_ucvtf >>
  reduce_ucvtf >> reduce_ucvtf >> reduce_ucvtf >> reduce_ucvtf >>
  reduce_ucvtf >> reduce_ucvtf >> reduce_ucvtf >> reduce_ucvtf >>
  reduce_ucvtf >> reduce_ucvtf >>
  resolve_see_tests >>
  simp_tac bool_ss [LET_THM]
QED
