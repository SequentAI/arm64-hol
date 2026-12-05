Theory aslSimSimdThreeSame
Ancestors arm64Asl arm64Isa aslSimSimdThreeSameArith aslSimSimdThreeSameCompare
          aslSimSimdThreeSameLogic aslSimSimdThreeSamePair aslSimSimdThreeSameShift
          aslSimSimdThreeSameWrapping
Libs wordsLib

Theorem asl_sim_simd_three_same:
  asl_sim_both (SimdThreeSame scalar q u size opc d n m)
Proof
  Cases_on `three_same_ok scalar q u size opc` >-
    (wordsLib.Cases_on_word_value `opc` >>
     (ALL_TAC >-
      (gvs[three_same_ok_def, LET_THM] >>
       simp[three_same_halving, three_same_saturating, three_same_compare,
            three_same_min_max, three_same_wrapping, three_same_logical,
            three_same_pairwise, three_same_shift]))) >>
  simp[asl_sim_both_def, asl_sim_def, asl_sim_full_def, encode_def]
QED
