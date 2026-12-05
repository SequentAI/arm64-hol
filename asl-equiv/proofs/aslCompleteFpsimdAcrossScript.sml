Theory aslCompleteFpsimdAcross
Ancestors aslCompleteCommon aslCompleteFpsimdPending arm64Isa
Libs aslCompleteFpsimdLib wordsLib

open aslCompleteFpsimdLib

val reduce_group = reduce_fpsimd ``(w:word32) && 0x8f3e0c00w = 0x0e300800w``

val reject_fp = reject_floating_tac [asl_fpsimd_reduce_fp_pending_def, asl_fpsimd_fp16_pending_def] reject_with_exec

val reject_integer =
  decode_layout_tac ``across_ok s q u size opc``
    ``(w2w ((w:word32) >>> 12) : word5)`` reject_with_exec

Theorem asl_fpsimd_across_rejects:
  w && 0x8f3e0c00w = 0x0e300800w ∧
  w && 0x50000000w ≠ 0x10000000w ∧
  ¬across_ok (word_bit 28 w) (word_bit 30 w) (word_bit 29 w)
      (w2w (w >>> 22)) (w2w (w >>> 12)) ∧
  ¬asl_fpsimd_reduce_fp_pending w ∧ ¬asl_fpsimd_fp16_pending w ∧
  SEE_ref.read_from a.regstate = -1 ∧ asl_decode_progress res ⇒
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
  on_see 32 32 reject_integer >>
  on_see 33 33 reject_integer >>
  on_see 245 245 reject_fp >>
  on_see 246 246 reject_fp >>
  on_see 369 369 reject_fp >>
  on_see 370 370 reject_fp >>
  on_see 371 371 reject_fp >>
  on_see 372 372 reject_fp >>
  on_see 373 373 reject_fp >>
  on_see 374 374 reject_fp >>
  on_see 375 375 reject_fp >>
  on_see 376 376 reject_fp >>
  on_see 377 377 reject_fp >>
  on_see 378 378 reject_fp >>
  on_see 379 379 reject_fp >>
  on_see 380 380 reject_fp >>
  on_see 381 381 reject_fp >>
  on_see 382 382 reject_fp >>
  on_see 383 383 reject_fp >>
  on_see 384 384 reject_fp >>
  on_see 762 762 reject_integer >>
  on_see 763 763 reject_integer >>
  on_see 842 842 reject_integer >>
  on_see 843 843 reject_integer >>
  on_see 844 844 reject_integer >>
  on_see 845 845 reject_integer
QED
