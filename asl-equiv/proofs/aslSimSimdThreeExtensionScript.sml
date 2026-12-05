Theory aslSimSimdThreeExtension
Ancestors arm64Asl arm64Isa aslSimSimdRdm aslSimSimdDot
Libs wordsLib

Theorem asl_sim_simd_three_extension:
  asl_sim_full (SimdThreeExtension scalar q u size opc d n m)
Proof
  Cases_on `three_extension_ok scalar q u size opc` >-
    (wordsLib.Cases_on_word_value `opc` >>
     (ALL_TAC >-
      (gvs[three_extension_ok_def] >>
       simp[three_extension_rdm, three_extension_dot_matrix]))) >>
  simp[asl_sim_full_def, encode_def]
QED
