Theory aslCompleteFpsimdThreeDifferent
Ancestors aslCompleteCommon arm64Isa
Libs aslCompleteFpsimdLib aslCompleteLib wordsLib

open aslCompleteFpsimdLib

val reduce_different = reduce_fpsimd ``(w:word32) && 0x8f200c00w = 0x0e200000w``

val reject_different =
  decode_layout_tac ``three_different_ok s q u size opc``
    ``(w2w ((w:word32) >>> 11) : word5)`` reject_with_exec

Theorem asl_fpsimd_three_different_rejects:
  w && 0x8f200c00w = 0x0e200000w ∧
  w && 0x50000000w ≠ 0x10000000w ∧
  ¬three_different_ok (word_bit 28 w) (word_bit 30 w) (word_bit 29 w)
      (w2w (w >>> 22)) (w2w (w >>> 11)) ∧
  SEE_ref.read_from a.regstate = -1 ∧ asl_decode_progress res ⇒
  (res,z) ∉ DecodeA64_DataProcFPSIMD pc w a
Proof
  strip_tac >>
  drule_then assume_tac undefined_not_progress >>
  unfold_fpsimd >>
  reduce_different >> reduce_different >> reduce_different >> reduce_different >>
  reduce_different >> reduce_different >> reduce_different >> reduce_different >>
  reduce_different >> reduce_different >> reduce_different >> reduce_different >>
  reduce_different >> reduce_different >> reduce_different >> reduce_different >>
  reduce_different >> reduce_different >> reduce_different >> reduce_different >>
  reduce_different >> reduce_different >> reduce_different >> reduce_different >>
  rpt split_fpsimd >>
  close_undefined >>
  on_see 27 28 reject_different >>
  on_see 29 30 reject_different >>
  on_see 715 750 reject_different >>
  on_see 751 752 reject_different >>
  on_see 753 758 reject_different >>
  on_see 759 760 reject_different >>
  on_see 761 764 reject_different >>
  on_see 765 766 reject_different >>
  on_see 767 849 reject_different >>
  on_see 850 851 reject_different >>
  on_see 852 863 reject_different >>
  on_see 864 879 reject_different >>
  on_see 880 881 reject_different >>
  on_see 882 882 reject_different >>
  on_see 891 891 reject_different >>
  on_see 892 892 reject_different
QED
