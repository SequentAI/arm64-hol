Theory aslCompleteFpsimdFp16Misc
Ancestors aslCompleteCommon aslCompleteFpsimdPending arm64Isa
Libs aslCompleteFpsimdLib wordsLib

open aslCompleteFpsimdLib

val reduce_group = reduce_fpsimd ``(w:word32) && 0x8f3e0c00w = 0x0e380800w``

val reject_fp = reject_floating_tac [asl_fpsimd_fp16_pending_def] reject_with_exec

Theorem asl_fpsimd_fp16_misc_rejects:
  w && 0x8f3e0c00w = 0x0e380800w ∧
  w && 0x50000000w ≠ 0x10000000w ∧
  ¬asl_fpsimd_fp16_pending w ∧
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
  on_see 215 215 reject_fp >>
  on_see 217 217 reject_fp >>
  on_see 250 250 reject_fp >>
  on_see 252 252 reject_fp >>
  on_see 254 254 reject_fp >>
  on_see 256 256 reject_fp >>
  on_see 258 258 reject_fp >>
  on_see 260 260 reject_fp >>
  on_see 262 262 reject_fp >>
  on_see 264 264 reject_fp >>
  on_see 268 268 reject_fp >>
  on_see 270 270 reject_fp >>
  on_see 276 276 reject_fp >>
  on_see 278 278 reject_fp >>
  on_see 280 280 reject_fp >>
  on_see 282 282 reject_fp >>
  on_see 299 299 reject_fp >>
  on_see 301 301 reject_fp >>
  on_see 303 303 reject_fp >>
  on_see 305 305 reject_fp >>
  on_see 307 307 reject_fp >>
  on_see 309 309 reject_fp >>
  on_see 311 311 reject_fp >>
  on_see 313 313 reject_fp >>
  on_see 315 315 reject_fp >>
  on_see 317 317 reject_fp >>
  on_see 319 319 reject_fp >>
  on_see 321 321 reject_fp >>
  on_see 323 323 reject_fp >>
  on_see 325 325 reject_fp >>
  on_see 327 327 reject_fp >>
  on_see 329 329 reject_fp >>
  on_see 424 424 reject_fp >>
  on_see 426 426 reject_fp >>
  on_see 432 432 reject_fp >>
  on_see 442 442 reject_fp >>
  on_see 444 444 reject_fp >>
  on_see 446 446 reject_fp >>
  on_see 448 448 reject_fp >>
  on_see 450 450 reject_fp >>
  on_see 452 452 reject_fp >>
  on_see 454 454 reject_fp >>
  on_see 463 463 reject_fp >>
  on_see 465 465 reject_fp >>
  on_see 471 471 reject_fp >>
  on_see 773 773 reject_fp >>
  on_see 775 775 reject_fp >>
  on_see 777 777 reject_fp >>
  on_see 779 779 reject_fp
QED
