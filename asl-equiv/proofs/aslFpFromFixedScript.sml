Theory aslFpFromFixed
Ancestors aslFpRatio aslFpUnpack aslFpStatus armv9_p3 binary64 binary64Arith binary64Flags arm64Fp
Libs aslEvalLib intLib wordsLib RealField cv_transLib

val _ = diminish_srw_ss ["REAL_REDUCE", "RMULCANON", "RMULRELNORM"]

Triviality f64_zero_code:
  k < 0x8000000000000000 ⇒
  (f64_is_zero (f64_with_sign sign (n2w k)) ⇔ k = 0)
Proof
  strip_tac >>
  `k < 0x10000000000000000` by decide_tac >>
  `k + 0x8000000000000000 < 0x10000000000000000` by decide_tac >>
  Cases_on `sign` >>
  simp[f64_is_zero_def, f64_with_sign_def, f64_code_def, wordsTheory.dimword_def,
    arithmeticTheory.LESS_MOD, arithmeticTheory.ADD_MOD]
QED

Theorem nearest_ratio_nonzero:
  0 < d ∧ d ≤ n ⇒ ¬f64_is_zero (f64_round_mode roundTiesToEven sign n d)
Proof
  strip_tac >>
  `d ≠ 0` by decide_tac >>
  PURE_REWRITE_TAC [f64_round_mode_def, f64_round_def, LET_THM] >>
  asm_rewrite_tac [] >>
  Cases_on `(2 ** 54 - 1) * 2 ** 2044 * d ≤ n`
  >- (asm_simp_tac bool_ss [f64_round_magnitude_def, LET_THM] >>
      Cases_on `sign` >> asm_rewrite_tac[] >> EVAL_TAC) >>
  `n < f64_magnitude 0x7ff0000000000000 * d` by
    (irule arithmeticTheory.LET_TRANS >>
     qexists_tac `(2 ** 54 - 1) * 2 ** 2044 * d` >>
     conj_tac
     >- asm_simp_tac (srw_ss()) [arithmeticTheory.LT_MULT_RCANCEL, f64_magnitude_endpoints] >>
     decide_tac) >>
  qabbrev_tac `lo = f64_bracket 63 n d 0 0x7ff0000000000000` >>
  `lo < 0x7ff0000000000000 ∧ n < f64_magnitude (lo + 1) * d` by
    (mp_tac (Q.SPECL [`63`, `n`, `d`, `0`, `0x7ff0000000000000`]
               f64_bracket_correct) >>
     asm_simp_tac arith_ss [f64_magnitude_endpoints, Abbr `lo`]) >>
  `0 < lo` by
    (CCONTR_TAC >>
     `lo = 0` by decide_tac >>
     fs[EVAL ``f64_magnitude 1``]) >>
  asm_simp_tac bool_ss [f64_round_magnitude_def, LET_THM, markerTheory.Abbrev_def] >>
  qpat_assum `Abbrev (lo = _)`
    (PURE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  `lo < 0x8000000000000000 ∧ lo + 1 < 0x8000000000000000` by decide_tac >>
  rpt (COND_CASES_TAC >>
       asm_simp_tac bool_ss [f64_zero_code, EVAL ``f64_is_zero f64_nan``]) >>
  decide_tac
QED

Triviality from_int_zero:
  f64_from_int roundTiesToEven 0 = (clear_flags,0w)
Proof
  CONV_TAC cv_eval
QED

Triviality from_int_ratio:
  z ≠ 0 ⇒ f64_from_int roundTiesToEven z =
    f64_round_flags roundTiesToEven (z < 0) (Num (ABS z) * 2 ** 1074) 1
Proof
  strip_tac >>
  `0 < Num (ABS z)` by
    (Cases_on `z` using integerTheory.INT_NUM_CASES >> fs[]) >>
  `Num (ABS (z * &(2 ** 1074))) = Num (ABS z) * 2 ** 1074` by
    (Cases_on `z` using integerTheory.INT_NUM_CASES >>
     simp_tac bool_ss [integerTheory.INT_ABS_MUL, integerTheory.INT_ABS_NUM,
       integerTheory.INT_ABS_NEG, integerTheory.INT_OF_NUM_MUL, integerTheory.INT_MUL_LZERO,
       integerTheory.NUM_OF_INT, integerTheory.INT_MUL_LNEG, arithmeticTheory.MULT_CLAUSES]) >>
  `z * &(2 ** 1074) < 0 ⇔ z < 0` by
    simp[integerTheory.INT_MUL_SIGN_CASES] >>
  `0 < Num (ABS z) * 2 ** 1074` by simp[] >>
  `1 ≤ Num (ABS z) * 2 ** 1074` by decide_tac >>
  simp_tac bool_ss [f64_from_int_def, f64_round_integer_units_def, LET_THM] >>
  asm_rewrite_tac[] >>
  simp_tac bool_ss [f64_round_flags_def, LET_THM, pairTheory.pair_case_def, pairTheory.UNCURRY_DEF] >>
  asm_simp_tac bool_ss [nearest_ratio_nonzero, EVAL ``0 < (1:num)``]
QED

val from_fixed_cmp = aslEvalLib.exec_cmp_with [``armv9_p3$FPRound__1``, ``lem_num$realPowInteger``]
  (computeLib.add_thms
    [SIMP_CONV (srw_ss()) [lem_numTheory.realFromFrac_def, realPowInteger_of_num]
       ``realPowInteger (realFromFrac 20 10) 0``])

val from_fixed_step = Lib.with_flag (aslEvalLib.exec_compset, from_fixed_cmp) aslEvalLib.EXEC_LHS_STEP_TAC

Triviality fixed_to_fp64_algorithm:
  dimindex(:'a) = 32 ∨ dimindex(:'a) = 64 ⇒
  (FixedToFP (operand:'a word) 0 unsigned <|FPCRType_bits := 0w|> FPRounding_TIEEVEN 64 a :
       (word64,exception) state_result # regstate sequential_state -> bool) =
  if (if unsigned then &(w2n operand) else w2i operand) = 0 then {(Value 0w,a)}
  else FPRound__1 (real_of_int (if unsigned then &(w2n operand) else w2i operand))
         <|FPCRType_bits := 0w|> FPRounding_TIEEVEN 64 a
Proof
  strip_tac >> Cases_on `unsigned` >>
  from_fixed_step >> from_fixed_step >> from_fixed_step >> from_fixed_step >>
  from_fixed_step >> from_fixed_step >> from_fixed_step >> from_fixed_step >>
  asm_simp_tac (srw_ss()) [wordsTheory.word_len_def, lemTheory.w2ui_def,
    lem_numTheory.realFromFrac_def, realPowInteger_of_num] >>
  simp[realTheory.REAL_DIV_LZERO] >>
  rpt (COND_CASES_TAC >> asm_simp_tac bool_ss []) >>
  from_fixed_step >> from_fixed_step >> from_fixed_step >> from_fixed_step >>
  REFL_TAC
QED

Triviality from_int_ratio_real:
  real_of_int z =
    if z < 0 then -(&(Num (ABS z) * 2 ** 1074) / (&1 * 2r pow 1074))
    else &(Num (ABS z) * 2 ** 1074) / (&1 * 2r pow 1074)
Proof
  `(&(Num (ABS z) * 2 ** 1074) / 2r pow 1074) = &Num (ABS z)` by
    (PURE_ONCE_REWRITE_TAC [GSYM realTheory.REAL_OF_NUM_MUL] >>
     PURE_ONCE_REWRITE_TAC [GSYM realTheory.REAL_OF_NUM_POW] >>
     `(2r pow 1074) ≠ 0` by simp[realTheory.POW_NZ] >>
     asm_simp_tac bool_ss [realTheory.real_div, GSYM realTheory.REAL_MUL_ASSOC,
       realTheory.REAL_MUL_RINV, realTheory.REAL_MUL_RID]) >>
  simp_tac bool_ss [realTheory.REAL_MUL_LID] >>
  asm_simp_tac bool_ss [] >>
  mp_tac (Q.INST [`p` |-> `1:real`] binary64RoundProofTheory.signed_integral_units) >>
  simp_tac (srw_ss()) [realTheory.real_div, realTheory.REAL_INV1]
QED

Triviality from_int_no_underflow:
  2 ** 52 ≤ n ⇒
  fp_arith_round 0w n 1 (f64_round_flags roundTiesToEven s n 1) =
    (case f64_round_flags roundTiesToEven s n 1 of
     (ieee,w) => fp_result w (fp_round_exceptions ieee))
Proof
  strip_tac >>
  `¬(n < 2 ** 52)` by decide_tac >>
  simp_tac bool_ss [f64_round_flags_def, LET_THM, pairTheory.pair_case_def, pairTheory.UNCURRY_DEF] >>
  asm_simp_tac bool_ss ([fp_arith_round_def, LET_THM, pairTheory.UNCURRY_DEF,
    wordsTheory.word_bit_0, arithmeticTheory.MULT_CLAUSES, combinTheory.K_THM,
    wordsTheory.WORD_OR_CLAUSES] @ type_rws ``:flags``)
QED

Theorem fixed_to_fp64:
  dimindex(:'a) = 32 ∨ dimindex(:'a) = 64 ⇒
  HaveAltFP () a = {(Value F,a)} ∧ HaveAArch64 () a = {(Value T,a)} ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ∧
  z = (if unsigned then &(w2n (operand:'a word)) else w2i operand) ∧
  f64_from_int roundTiesToEven z = (ieee,w) ⇒
  FixedToFP operand 0 unsigned <|FPCRType_bits := 0w|> FPRounding_TIEEVEN 64 a =
  {(Value (w:word64),fpsr_sticky (fp_round_exceptions ieee) a)}
Proof
  disch_then (PURE_REWRITE_TAC o single o MATCH_MP fixed_to_fp64_algorithm) >>
  strip_tac >>
  qpat_x_assum `z = if unsigned then _ else _` (PURE_REWRITE_TAC o single o SYM) >>
  Cases_on `z = 0`
  >- fs[from_int_zero, fpsr_sticky_zero, fp_round_exceptions_def, binary_ieeeTheory.clear_flags_def] >>
  asm_rewrite_tac[] >>
  `0 < Num (ABS z)` by (Cases_on `z` using integerTheory.INT_NUM_CASES >> fs[]) >>
  `0 < Num (ABS z) * 2 ** 1074` by simp[] >>
  `2 ** 52 ≤ Num (ABS z) * 2 ** 1074` by
    (irule arithmeticTheory.LESS_EQ_TRANS >>
     qexists_tac `2 ** 1074` >>
     conj_tac
     >- simp[arithmeticTheory.EXP_BASE_LE_IFF] >>
     `(1:num) * 2 ** 1074 ≤ Num (ABS z) * 2 ** 1074` by
       asm_simp_tac arith_ss [arithmeticTheory.LE_MULT_RCANCEL] >>
     fs[arithmeticTheory.MULT_LEFT_1]) >>
  `fp_arith_round 0w (Num (ABS z) * 2 ** 1074) 1
     (f64_round_flags roundTiesToEven (z < 0) (Num (ABS z) * 2 ** 1074) 1) =
     fp_result w (fp_round_exceptions ieee)` by
    (drule_then (PURE_ONCE_REWRITE_TAC o single) from_int_no_underflow >>
     qpat_assum `z ≠ 0` (PURE_REWRITE_TAC o single o GSYM o MATCH_MP from_int_ratio) >>
     asm_simp_tac bool_ss [pairTheory.pair_case_def, pairTheory.UNCURRY_DEF]) >>
  qspecl_then [`Num (ABS z) * 2 ** 1074`, `1:num`, `real_of_int z`, `z < 0`,
      `a`, `fp_result w (fp_round_exceptions ieee)`] mp_tac
    (GENL [``n:num``, ``d:num``, ``v:real``, ``negative:bool``, ``a:regstate sequential_state``,
           ``result:word64 arm_fp_result``] fp_round_ratio64) >>
  asm_simp_tac (srw_ss()) [from_int_ratio_real, fp_result_def]
QED
