Theory aslCompleteFpsimdTwoMisc
Ancestors aslCompleteCommon aslCompleteFpsimdPending arm64Isa
Libs aslCompleteFpsimdLib wordsLib

open aslCompleteFpsimdLib

val reduce_group = reduce_fpsimd ``(w:word32) && 0x8f3e0c00w = 0x0e200800w``

val reject_fp = reject_floating_tac [asl_fpsimd_two_misc_fp_pending_def, asl_fpsimd_bf16_pending_def] reject_with_exec

val reject_frint_layout =
  reject_floating_tac [asl_fpsimd_two_misc_fp_pending_def] reject_frint

val reject_integer =
  decode_layout_tac ``two_misc_ok s q u size opc``
    ``(w2w ((w:word32) >>> 12) : word5)`` reject_with_exec

val reject_reciprocal = reject_integer >> (fn (asms,g) =>
  CONTR_TAC (aslCompleteLib.word_implies (aslCompleteLib.word_facts asms) F) (asms,g))

Theorem asl_fpsimd_two_misc_rejects:
  w && 0x8f3e0c00w = 0x0e200800w ∧
  w && 0x50000000w ≠ 0x10000000w ∧
  ¬two_misc_ok (word_bit 28 w) (word_bit 30 w) (word_bit 29 w)
      (w2w (w >>> 22)) (w2w (w >>> 12)) ∧
  ¬asl_fpsimd_two_misc_fp_pending w ∧ ¬asl_fpsimd_bf16_pending w ∧
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧ asl_decode_progress res ⇒
  (res,z) ∉ DecodeA64_DataProcFPSIMD pc w a
Proof
  strip_tac >>
  drule_then assume_tac undefined_not_progress >>
  unfold_fpsimd >>
  reduce_group >> reduce_group >> reduce_group >> reduce_group >>
  reduce_group >> reduce_group >> reduce_group >> reduce_group >>
  reduce_group >> reduce_group >> reduce_group >> reduce_group >>
  reduce_group >> reduce_group >> reduce_group >> reduce_group >>
  reduce_group >> reduce_group >> reduce_group >> reduce_group >>
  reduce_group >> reduce_group >> reduce_group >> reduce_group >>
  rpt split_fpsimd >>
  close_undefined >>
  on_see 2 2 reject_integer >>
  on_see 3 3 reject_integer >>
  on_see 4 4 reject_integer >>
  on_see 5 5 reject_integer >>
  on_see 73 73 reject_fp >>
  on_see 125 125 reject_integer >>
  on_see 126 126 reject_integer >>
  on_see 129 129 reject_integer >>
  on_see 130 130 reject_integer >>
  on_see 131 131 reject_integer >>
  on_see 132 132 reject_integer >>
  on_see 133 133 reject_integer >>
  on_see 134 134 reject_integer >>
  on_see 135 135 reject_integer >>
  on_see 136 136 reject_integer >>
  on_see 149 149 reject_integer >>
  on_see 150 150 reject_integer >>
  on_see 152 152 reject_integer >>
  on_see 216 216 reject_fp >>
  on_see 218 218 reject_fp >>
  on_see 251 251 reject_fp >>
  on_see 253 253 reject_fp >>
  on_see 255 255 reject_fp >>
  on_see 257 257 reject_fp >>
  on_see 259 259 reject_fp >>
  on_see 261 261 reject_fp >>
  on_see 263 263 reject_fp >>
  on_see 265 265 reject_fp >>
  on_see 269 269 reject_fp >>
  on_see 271 271 reject_fp >>
  on_see 277 277 reject_fp >>
  on_see 279 279 reject_fp >>
  on_see 281 281 reject_fp >>
  on_see 283 283 reject_fp >>
  on_see 298 298 reject_fp >>
  on_see 300 300 reject_fp >>
  on_see 302 302 reject_fp >>
  on_see 304 304 reject_fp >>
  on_see 306 306 reject_fp >>
  on_see 308 308 reject_fp >>
  on_see 310 310 reject_fp >>
  on_see 312 312 reject_fp >>
  on_see 314 314 reject_fp >>
  on_see 316 316 reject_fp >>
  on_see 318 318 reject_fp >>
  on_see 320 320 reject_fp >>
  on_see 322 322 reject_fp >>
  on_see 324 324 reject_fp >>
  on_see 326 326 reject_fp >>
  on_see 328 328 reject_fp >>
  on_see 330 330 reject_fp >>
  on_see 331 331 reject_fp >>
  on_see 332 332 reject_fp >>
  on_see 333 333 reject_fp >>
  on_see 425 425 reject_fp >>
  on_see 427 427 reject_fp >>
  on_see 433 433 reject_fp >>
  on_see 434 434 reject_frint_layout >>
  on_see 435 435 reject_frint_layout >>
  on_see 436 436 reject_frint_layout >>
  on_see 437 437 reject_frint_layout >>
  on_see 443 443 reject_fp >>
  on_see 445 445 reject_fp >>
  on_see 447 447 reject_fp >>
  on_see 449 449 reject_fp >>
  on_see 451 451 reject_fp >>
  on_see 453 453 reject_fp >>
  on_see 455 455 reject_fp >>
  on_see 464 464 reject_fp >>
  on_see 466 466 reject_fp >>
  on_see 472 472 reject_fp >>
  on_see 707 707 reject_integer >>
  on_see 718 718 reject_integer >>
  on_see 739 739 reject_integer >>
  on_see 740 740 reject_integer >>
  on_see 741 741 reject_integer >>
  on_see 754 754 reject_integer >>
  on_see 755 755 reject_integer >>
  on_see 756 756 reject_integer >>
  on_see 757 757 reject_integer >>
  on_see 774 774 reject_fp >>
  on_see 776 776 reject_fp >>
  on_see 778 778 reject_fp >>
  on_see 780 780 reject_fp >>
  on_see 814 814 reject_integer >>
  on_see 867 867 reject_integer >>
  on_see 868 868 reject_integer >>
  on_see 869 869 reject_integer >>
  on_see 870 870 reject_integer >>
  on_see 941 941 reject_integer >>
  on_see 942 942 reject_integer >>
  on_see 943 943 reject_integer >>
  on_see 944 944 reject_integer >>
  on_see 945 945 reject_integer >>
  on_see 946 946 reject_integer >>
  on_see 995 995 reject_integer >>
  on_see 996 996 reject_integer >>
  on_see 997 997 reject_integer >>
  on_see 998 998 reject_integer >>
  on_see 1023 1023 reject_reciprocal >>
  on_see 1024 1024 reject_reciprocal >>
  on_see 1034 1034 reject_integer >>
  reject_with_exec >> reject_with_exec
QED
