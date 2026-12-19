Theory aslFpRatio
Ancestors aslFpRound aslFpStatus binary64Arith binary64Flags arm64Fp
Libs RealField intLib

val _ = diminish_srw_ss ["REAL_REDUCE", "RMULCANON", "RMULRELNORM"]

Triviality ratio_sign:
  0 < (n:num) ∧ 0 < (d:num) ∧
  v = (if negative then -(&n / (&d * 2r pow 1074)) else &n / (&d * 2r pow 1074)) ⇒
  v ≠ 0 ∧ (v < 0 ⇔ negative)
Proof
  strip_tac >>
  `0 < (&n / (&d * 2r pow 1074):real)` by
    simp[realTheory.REAL_LT_DIV, realTheory.REAL_LT_MUL, realTheory.REAL_POW_LT] >>
  Cases_on `negative` >> fs[] >> RealField.REAL_ASM_ARITH_TAC
QED

Triviality ratio_exceptions:
  0 < (n:num) ⇒
  fp_arith_round 0w n d (f64_round_flags roundTiesToEven s n d) =
  (case f64_round_flags roundTiesToEven s n d of
   (ieee,w) => fp_result w
     (fp_round_exceptions ieee || if ieee.Underflow_BeforeRounding then 8w else 0w))
Proof
  strip_tac >>
  `n ≠ 0` by decide_tac >>
  asm_simp_tac bool_ss [fp_arith_round_def, LET_THM, wordsTheory.word_bit_0,
    pairTheory.UNCURRY_DEF, pairTheory.pair_case_def, pairTheory.PAIR] >>
  simp_tac bool_ss
    ([f64_round_flags_def, LET_THM, pairTheory.FST, pairTheory.SND,
      pairTheory.UNCURRY_DEF, pairTheory.pair_case_def, CONJ_COMM, combinTheory.K_THM] @
     type_rws ``:flags``) >>
  asm_simp_tac bool_ss
    ([fp_arith_round_def, LET_THM, wordsTheory.word_bit_0, pairTheory.UNCURRY_DEF,
      CONJ_COMM, combinTheory.K_THM] @ type_rws ``:flags``)
QED

Theorem fp_round_ratio64:
  0 < (n:num) ∧ 0 < (d:num) ∧
  v = (if negative then -(&n / (&d * 2r pow 1074)) else &n / (&d * 2r pow 1074)) ∧
  HaveAltFP () a = {(Value F,a)} ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ∧
  HaveAArch64 () a = {(Value T,a)} ∧
  fp_arith_round 0w n d (f64_round_flags roundTiesToEven negative n d) = result ⇒
  (FPRound__1 v <|FPCRType_bits := 0w|> FPRounding_TIEEVEN 64 a :
    (word64,exception) state_result # regstate sequential_state -> bool) =
  {(Value result.value, fpsr_sticky result.exceptions a)}
Proof
  strip_tac >>
  drule_all_then strip_assume_tac ratio_sign >>
  namedCases_on `f64_round_flags roundTiesToEven negative n d` ["ieee value"] >>
  qpat_assum `0 < d` (mp_tac o MATCH_MP (Q.INST [`m` |-> `roundTiesToEven`,
    `s` |-> `negative`, `n` |-> `n`] f64_round_flags_correct)) >>
  asm_simp_tac bool_ss [pairTheory.PAIR_MAP, combinTheory.I_THM] >>
  qpat_assum `v = if negative then _ else _` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
  disch_then (assume_tac o SIMP_RULE bool_ss [pairTheory.FST, pairTheory.SND] o SYM) >>
  qpat_x_assum `v = if negative then _ else _` kall_tac >>
  `(float_round_with_flags roundTiesToEven (v < 0) v : flags # (52,11) float) =
    (ieee,fp64_to_float value)` by asm_rewrite_tac[] >>
  drule_all_then (PURE_ONCE_REWRITE_TAC o single) fp_round64_nearest >>
  `result = fp_result value
    (fp_round_exceptions ieee || if ieee.Underflow_BeforeRounding then 8w else 0w)` by
    (qpat_x_assum `fp_arith_round _ _ _ _ = result`
       (PURE_ONCE_REWRITE_TAC o single o SYM) >>
     qpat_assum `f64_round_flags _ _ _ _ = (ieee,value)`
       (PURE_ONCE_REWRITE_TAC o single o SYM) >>
     qpat_assum `0 < (n:num)`
       (PURE_ONCE_REWRITE_TAC o single o MATCH_MP ratio_exceptions) >>
     asm_simp_tac bool_ss [pairTheory.UNCURRY_DEF, pairTheory.pair_case_def]) >>
  simp_tac bool_ss [machine_ieeeTheory.float_to_fp64_fp64_to_float, combinTheory.K_THM,
    pairTheory.PAIR_EQ, GSYM wordsTheory.WORD_OR_ASSOC] >>
  Cases_on `ieee.Underflow_BeforeRounding` >>
  Cases_on `ieee.Overflow` >> Cases_on `ieee.Precision` >>
  asm_simp_tac (bool_ss ++ wordsLib.WORD_GROUND_ss)
    ([fp_result_def, fp_round_exceptions_def, wordsTheory.WORD_OR_CLAUSES, combinTheory.K_THM,
      AC wordsTheory.WORD_OR_ASSOC wordsTheory.WORD_OR_COMM] @
     type_rws ``:word64 arm_fp_result``)
QED
