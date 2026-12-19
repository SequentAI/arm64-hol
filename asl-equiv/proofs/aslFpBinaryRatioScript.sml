Theory aslFpBinaryRatio
Ancestors aslFpRatio binary64Arith binary64 binary64Flags arm64Fp
Libs RealField intLib

val _ = diminish_srw_ss ["REAL_REDUCE", "RMULCANON", "RMULRELNORM"]

Theorem finite_units_nonzero:
  f64_is_finite x ∧ ¬f64_is_zero x ⇒ 0 < f64_units x
Proof
  strip_tac >>
  simp[f64_units_def] >>
  `0 < f64_code x ∧ f64_code x < 0x7ff0000000000000` by
    (gvs[f64_is_zero_def, f64_is_finite_def, f64_exp_def, arithmeticTheory.DIV_LT_X] >>
     decide_tac) >>
  metis_tac[f64_magnitude_endpoints, f64_magnitude_strict_mono,
            arithmeticTheory.LESS_IMP_LESS_OR_EQ]
QED

Theorem fp64_finite_real:
  f64_is_finite x ⇒
  float_to_real (fp64_to_float x) =
    if f64_sign x then -(&f64_units x / 2r pow 1074) else &f64_units x / 2r pow 1074
Proof
  strip_tac >>
  `float_is_finite (fp64_to_float x)` by asm_rewrite_tac[GSYM f64_decode_classification] >>
  pop_assum (fn th => mp_tac (MATCH_MP
    (GEN_ALL binary_ieeeTheory.float_is_finite_float_value) th)) >>
  asm_simp_tac bool_ss [f64_value_units, TypeBase.one_one_of ``:float_value``] >>
  Cases_on `f64_sign x` >>
  asm_simp_tac bool_ss [f64_signed_units_def, intrealTheory.real_of_int_neg,
    intrealTheory.real_of_int_num, realTheory.neg_rat]
QED

Theorem binary64_mul_real:
  f64_is_finite x ∧ f64_is_finite y ⇒
  float_to_real (fp64_to_float x) * float_to_real (fp64_to_float y) =
  if f64_sign x ≠ f64_sign y then
    -(&(f64_units x * f64_units y) / (&(2 ** 1074) * 2r pow 1074))
  else &(f64_units x * f64_units y) / (&(2 ** 1074) * 2r pow 1074)
Proof
  strip_tac >>
  asm_simp_tac bool_ss [fp64_finite_real, GSYM realTheory.REAL_OF_NUM_MUL,
    GSYM realTheory.REAL_OF_NUM_POW] >>
  qabbrev_tac `scale = 2r pow 1074` >>
  Cases_on `f64_sign x` >> Cases_on `f64_sign y` >>
  asm_simp_tac bool_ss [] >> RealField.REAL_FIELD_TAC
QED

Theorem binary64_div_real:
  f64_is_finite x ∧ f64_is_finite y ∧ ¬f64_is_zero y ⇒
  float_to_real (fp64_to_float x) / float_to_real (fp64_to_float y) =
  if f64_sign x ≠ f64_sign y then
    -(&(f64_units x * 2 ** 1074) / (&f64_units y * 2r pow 1074))
  else &(f64_units x * 2 ** 1074) / (&f64_units y * 2r pow 1074)
Proof
  strip_tac >>
  drule_all_then assume_tac finite_units_nonzero >>
  asm_simp_tac bool_ss [fp64_finite_real, GSYM realTheory.REAL_OF_NUM_MUL,
    GSYM realTheory.REAL_OF_NUM_POW] >>
  qabbrev_tac `scale = 2r pow 1074` >>
  `scale ≠ 0` by simp[Abbr `scale`, realTheory.POW_NZ] >>
  `(&f64_units y:real) ≠ 0` by simp[] >>
  Cases_on `f64_sign x` >> Cases_on `f64_sign y` >>
  asm_simp_tac bool_ss [] >> RealField.REAL_ASM_FIELD_TAC
QED

Theorem binary64_add_real:
  f64_is_finite x ∧ f64_is_finite y ∧ f64_signed_units x + f64_signed_units y = z ⇒
  float_to_real (fp64_to_float x) + float_to_real (fp64_to_float y) =
  if z < 0 then -(&Num (ABS z) / (&1 * 2r pow 1074)) else &Num (ABS z) / (&1 * 2r pow 1074)
Proof
  strip_tac >>
  `float_is_finite (fp64_to_float x) ∧ float_is_finite (fp64_to_float y)`
    by asm_rewrite_tac[GSYM f64_decode_classification] >>
  `∀w. f64_is_finite w ⇒
     float_to_real (fp64_to_float w) = real_of_int (f64_signed_units w) / 2r pow 1074` by
    (rpt strip_tac >> mp_tac (Q.SPEC `w` f64_value_units) >>
     fs[GSYM f64_decode_classification, binary_ieeeTheory.float_is_finite_float_value]) >>
  asm_simp_tac bool_ss [GSYM realTheory.REAL_ADD_RDISTRIB, realTheory.real_div,
    GSYM intrealTheory.real_of_int_add, realTheory.REAL_MUL_LID] >>
  qabbrev_tac `scale = 2r pow 1074` >>
  mp_tac (Q.INST [`p` |-> `scale`] binary64RoundProofTheory.signed_integral_units) >>
  simp_tac (srw_ss()) [realTheory.real_div, combinTheory.K_THM]
QED
