Theory aslCompleteFpsimdThreeSame
Ancestors aslCompleteCommon aslCompleteFpsimdPending arm64Isa
Libs aslCompleteFpsimdLib wordsLib

open aslCompleteFpsimdLib

val reduce_group = reduce_fpsimd ``(w:word32) && 0x8f200400w = 0x0e200400w``

val reject_fp = reject_floating_tac [asl_fpsimd_three_same_fp_pending_def] reject_with_exec

val reject_fhm = reject_fhm_tac ()

val reject_integer =
  decode_layout_tac ``three_same_ok s q u size opc``
    ``(w2w ((w:word32) >>> 11) : word5)`` reject_with_exec

Theorem asl_fpsimd_three_same_rejects:
  w && 0x8f200400w = 0x0e200400w ∧
  w && 0x50000000w ≠ 0x10000000w ∧
  ¬three_same_ok (word_bit 28 w) (word_bit 30 w) (word_bit 29 w)
      (w2w (w >>> 22)) (w2w (w >>> 11)) ∧
  ¬asl_fpsimd_three_same_fp_pending w ∧
  arm64_asl_full a ∧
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
  on_see 10 10 reject_integer >>
  on_see 11 11 reject_integer >>
  on_see 12 12 reject_integer >>
  on_see 13 13 reject_integer >>
  on_see 31 31 reject_integer >>
  on_see 44 44 reject_integer >>
  on_see 45 45 reject_integer >>
  on_see 46 46 reject_integer >>
  on_see 47 47 reject_integer >>
  on_see 86 86 reject_integer >>
  on_see 87 87 reject_integer >>
  on_see 88 88 reject_integer >>
  on_see 89 89 reject_integer >>
  on_see 137 137 reject_integer >>
  on_see 138 138 reject_integer >>
  on_see 139 139 reject_integer >>
  on_see 140 140 reject_integer >>
  on_see 141 141 reject_integer >>
  on_see 142 142 reject_integer >>
  on_see 143 143 reject_integer >>
  on_see 144 144 reject_integer >>
  on_see 145 145 reject_integer >>
  on_see 146 146 reject_integer >>
  on_see 147 147 reject_integer >>
  on_see 148 148 reject_integer >>
  on_see 208 208 reject_fp >>
  on_see 210 210 reject_fp >>
  on_see 220 220 reject_fp >>
  on_see 222 222 reject_fp >>
  on_see 224 224 reject_fp >>
  on_see 226 226 reject_fp >>
  on_see 228 228 reject_fp >>
  on_see 230 230 reject_fp >>
  on_see 232 232 reject_fp >>
  on_see 234 234 reject_fp >>
  on_see 236 236 reject_fp >>
  on_see 238 238 reject_fp >>
  on_see 240 240 reject_fp >>
  on_see 242 242 reject_fp >>
  on_see 343 343 reject_fp >>
  on_see 354 354 reject_fp >>
  on_see 356 356 reject_fp >>
  on_see 358 358 reject_fp >>
  on_see 360 360 reject_fp >>
  on_see 362 362 reject_fp >>
  on_see 364 364 reject_fp >>
  on_see 366 366 reject_fp >>
  on_see 368 368 reject_fp >>
  on_see 394 394 reject_fp >>
  on_see 396 396 reject_fp >>
  on_see 401 401 reject_fhm >>
  on_see 402 402 reject_fhm >>
  on_see 403 403 reject_fhm >>
  on_see 404 404 reject_fhm >>
  on_see 409 409 reject_fp >>
  on_see 421 421 reject_fp >>
  on_see 423 423 reject_fp >>
  on_see 429 429 reject_fp >>
  on_see 431 431 reject_fp >>
  on_see 468 468 reject_fp >>
  on_see 470 470 reject_fp >>
  on_see 474 474 reject_fp >>
  on_see 692 692 reject_integer >>
  on_see 693 693 reject_integer >>
  on_see 704 704 reject_integer >>
  on_see 705 705 reject_integer >>
  on_see 746 746 reject_integer >>
  on_see 747 747 reject_integer >>
  on_see 748 748 reject_integer >>
  on_see 749 749 reject_integer >>
  on_see 810 810 reject_integer >>
  on_see 811 811 reject_integer >>
  on_see 815 815 reject_integer >>
  on_see 816 816 reject_integer >>
  on_see 834 834 reject_integer >>
  on_see 835 835 reject_integer >>
  on_see 836 836 reject_integer >>
  on_see 837 837 reject_integer >>
  on_see 838 838 reject_integer >>
  on_see 839 839 reject_integer >>
  on_see 840 840 reject_integer >>
  on_see 841 841 reject_integer >>
  on_see 871 871 reject_integer >>
  on_see 872 872 reject_integer >>
  on_see 873 873 reject_integer >>
  on_see 874 874 reject_integer >>
  on_see 883 883 reject_integer >>
  on_see 884 884 reject_integer >>
  on_see 885 885 reject_integer >>
  on_see 886 886 reject_integer >>
  on_see 903 903 reject_integer >>
  on_see 904 904 reject_integer >>
  on_see 905 905 reject_integer >>
  on_see 906 906 reject_integer >>
  on_see 907 907 reject_integer >>
  on_see 908 908 reject_integer >>
  on_see 909 909 reject_integer >>
  on_see 910 910 reject_integer >>
  on_see 911 911 reject_integer >>
  on_see 912 912 reject_integer >>
  on_see 913 913 reject_integer >>
  on_see 914 914 reject_integer >>
  on_see 915 915 reject_integer >>
  on_see 916 916 reject_integer >>
  on_see 917 917 reject_integer >>
  on_see 918 918 reject_integer >>
  on_see 937 937 reject_integer >>
  on_see 938 938 reject_integer >>
  on_see 939 939 reject_integer >>
  on_see 940 940 reject_integer >>
  on_see 947 947 reject_integer >>
  on_see 948 948 reject_integer >>
  reject_with_exec >> reject_with_exec
QED
