Theory aslCompleteFpsimdDecode
Ancestors arm64Asl arm64Isa
Libs aslCompleteLib wordsLib

Theorem asl_dispatch_fpsimd:
  ((27 >< 25) w : word3) = 7w ⇒
  DecodeA64 pc w = DecodeA64_DataProcFPSIMD pc w
Proof
  strip_tac >>
  `((28 >< 25) w : word4) ≠ 0w ∧ ((28 >< 25) w : word4) ≠ 1w ∧
   ((28 >< 25) w : word4) ≠ 2w ∧ ((28 >< 25) w : word4) ≠ 3w ∧
   ((28 >< 26) w : word3) ≠ 4w ∧ ((28 >< 26) w : word3) ≠ 5w ∧
   ((25 >< 25) w : word1) ≠ 0w` by
    (pop_assum mp_tac >> blastLib.BBLAST_TAC) >>
  simp[armv9_p32Theory.DecodeA64_def, sail2_operators_mwordsTheory.subrange_vec_dec_def,
       sail2_valuesTheory.nat_of_int_def, integerTheory.INT_ABS_NUM]
QED
