Theory aslSimSimdData
Ancestors arm64Isa arm64Asl aslSimSimdAcross aslSimSimdCopy aslSimSimdExtract aslSimSimdImm
          aslSimSimdPermute aslSimSimdShiftImm aslSimSimdTable aslSimSimdThreeDifferent
          aslSimSimdThreeSame aslSimSimdTwoMisc

Definition asl_simd_data_instr_def:
  asl_simd_data_instr i ⇔
    case i of
      SimdImm _ _ _ _ _ => T
    | SimdPermute _ _ _ _ _ _ => T
    | SimdTable _ _ _ _ _ _ => T
    | SimdExtract _ _ _ _ _ => T
    | SimdAcross _ _ _ _ _ _ _ => T
    | SimdCopy _ _ _ _ _ _ _ => T
    | SimdThreeDifferent _ _ _ _ _ _ _ _ => T
    | SimdShiftImm _ _ _ _ _ _ _ _ => T
    | SimdTwoMisc _ _ _ _ _ _ _ => T
    | SimdThreeSame _ _ _ _ _ _ _ _ => T
    | _ => F
End

Theorem asl_simd_data_sim_both:
  asl_simd_data_instr i ⇒ asl_sim_both i
Proof
  Cases_on `i` >>
  simp[asl_simd_data_instr_def, asl_sim_simd_across, asl_sim_simd_copy, asl_sim_simd_extract, asl_sim_simd_imm,
       asl_sim_simd_permute, asl_sim_simd_shift_imm, asl_sim_simd_table, asl_sim_simd_three_different,
       asl_sim_simd_two_misc, asl_sim_simd_three_same]
QED
