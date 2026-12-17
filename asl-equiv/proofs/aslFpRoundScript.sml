Theory aslFpRound
Ancestors aslFpNormalize aslFpQuantize aslFpUnpack aslFpControl aslFpStatus
Libs aslEvalLib wordsLib intLib RealField

val _ = diminish_srw_ss ["REAL_REDUCE", "RMULCANON", "RMULRELNORM"]

Triviality round_constants:
  realFromFrac 0 10 = 0 ∧ realFromFrac 10 10 = 1 ∧
  realFromFrac 20 10 = 2 ∧ realFromFrac 5 10 = 1 / 2 ∧
  realPowInteger 2 52 = 2 pow 52
Proof
  simp[realPowInteger_of_num, lem_numTheory.realFromFrac_def] >>
  rpt conj_tac >> RealField.REAL_FIELD_TAC
QED

Triviality normalize_syntax:
  ((λp:int # real. SND p < 1) = (λ(e,m). m < 1)) ∧
  ((λp:int # real. (FST p - 1,SND p * 2)) = (λ(e,m). (e - 1,m * 2))) ∧
  ((λp:int # real. ¬(SND p < 2)) = (λ(e,m). ¬(m < 2))) ∧
  ((λp:int # real. (FST p + 1,SND p / 2)) = (λ(e,m). (e + 1,m / 2)))
Proof
  simp[FUN_EQ_THM, pairTheory.UNCURRY]
QED

Triviality normalize_first_iteration:
  (if x < 1 then WHILE (λ(e,m):int # real. m < 1)
    (λ(e,m). (e - 1,m * 2)) (-1,x * 2) else (0,x)) =
  sail2_values$while (0,x) (λ(e,m):int # real. m < 1) (λ(e,m). (e - 1,m * 2))
Proof
  CONV_TAC (RAND_CONV (PURE_ONCE_REWRITE_CONV [sail2_valuesAuxiliaryTheory.while_rw])) >>
  simp[sail2_valuesTheory.while_def]
QED

Triviality biased_exponent:
  max_int (e - -1022 + 1) 0 = if e + 1023 < 0 then 0 else e + 1023
Proof
  simp[armv9_p1Theory.max_int_def] >>
  Cases_on `e + 1023 < 0` >> intLib.ARITH_TAC
QED

Triviality simplify_bias:
  (e - -1022 + 1:int) = e + 1023 ∧
  (if e + 1023 ≤ 0 then 0 else e + 1023) =
    (if e + 1023 < 0 then 0 else e + 1023)
Proof
  conj_tac >- intLib.ARITH_TAC >>
  Cases_on `e + 1023 ≤ 0` >> Cases_on `e + 1023 < 0` >>
  asm_rewrite_tac[] >> intLib.ARITH_TAC
QED

Triviality rounding_power:
  realPowInteger 2 e = fp64_pow2 e
Proof
  Cases_on `e` using integerTheory.INT_NUM_CASES >>
  simp[fp64_pow2_of_num, fp64_pow2_neg_of_num,
       realPowInteger_of_num, realPowInteger_neg_of_num]
QED

val round_cmp = aslEvalLib.exec_cmp_with
  [``sail2_values$while``, ``lem_num$realPowInteger``,
   ``armv9_p3$HaveAltFP``, ``armv9_p3$IsFullA64Enabled``,
   ``armv9_p3$FPProcessException``, ``armv9_p1$integer_access``]
  (fn cmp => (computeLib.scrub_const cmp ``sail2_values$while``;
              computeLib.add_thms [round_constants] cmp))

val round_step =
  Lib.with_flag (aslEvalLib.exec_compset, round_cmp)
    (Lib.with_flag (aslEvalLib.rounds_per_step, 1) aslEvalLib.EXEC_LHS_STEP_TAC)

val zero_round_control = map EVAL
  [``get_FPCRType_AH <|FPCRType_bits := 0w|> = 1w``,
   ``get_FPCRType_FZ <|FPCRType_bits := 0w|> = 1w``,
   ``get_FPCRType_UFE <|FPCRType_bits := 0w|> = 1w``,
   ``get_FPCRType_FZ16 <|FPCRType_bits := 0w|> = 1w``]

Triviality rounding_fields_nonnegative:
  0 ≤ (bias:int) ∧ 0 ≤ (lower:int) ∧
  (if increment then
     if lower + 1 = 9007199254740992 then (bias + 1,4503599627370496)
     else (if lower + 1 = 4503599627370496 then 1 else bias,lower + 1)
   else (bias,lower)) = (biased_result,significand) ⇒
  0 ≤ biased_result ∧ 0 ≤ significand
Proof
  strip_tac >> Cases_on `increment` >>
  Cases_on `lower + 1 = 9007199254740992` >>
  Cases_on `lower + 1 = 4503599627370496` >>
  gvs[] >> intLib.ARITH_TAC
QED

Triviality round_pack_fields:
  0 ≤ e ∧ 0 ≤ m ⇒
  float_to_fp64 <|Sign := sign; Exponent := n2w (Num e); Significand := n2w (Num m)|> =
    ((sign @@ (i2w e:word11)):word12) @@ (i2w m:52 word)
Proof
  strip_tac >>
  asm_simp_tac (srw_ss()) [integer_wordTheory.i2w_def,
    GSYM integerTheory.INT_NOT_LE, machine_ieeeTheory.float_to_fp64_def,
    wordsTheory.word_concat_assoc] >>
  irule EQ_SYM >> irule wordsTheory.word_concat_assoc >> simp[]
QED

Triviality fp_round_algorithm:
  x ≠ 0 ∧
  HaveAltFP () a = {(Value F,a)} ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ∧
  HaveAArch64 () a = {(Value T,a)} ⇒
  (FPRound__1 x <|FPCRType_bits := 0w|> FPRounding_TIEEVEN 64 a : (word64,exception) state_result # regstate sequential_state -> bool) =
  (case fp64_round_quantize roundTiesToEven (x < 0)
    (sail2_values$while
      (sail2_values$while (0 : int, abs x)
        (λ(e,m). m < 1) (λ(e,m). (e - 1,m * 2)))
      (λ(e,m). 2 ≤ m) (λ(e,m). (e + 1,m / 2))) of
   (underflow,overflow,inexact,result) =>
     bindS (read_regS FPSR_ref) (λfpsr.
       seqS (write_regS FPSR_ref
         (fpsr with FPSR_Type_bits := fpsr.FPSR_Type_bits ||
          (if underflow then 8w else 0w) ||
          (if overflow then 4w else 0w) ||
          (if inexact then 16w else 0w)))
         (returnS result)) a)
Proof
  strip_tac >>
  Cases_on `x < 0` >>
  asm_simp_tac bool_ss [GSYM realTheory.REAL_NOT_LT, realTheory.abs] >>
  round_step >> round_step >> round_step >> round_step >> round_step >>
  round_step >> round_step >> round_step >> round_step >> round_step >>
  round_step >> round_step >> round_step >> round_step >> round_step >>
  round_step >> round_step >> round_step >> round_step >> round_step >>
  round_step >> round_step >> round_step >> round_step >> round_step >>
  round_step >> round_step >> round_step >> round_step >> round_step >>
  round_step >> round_step >> round_step >> round_step >> round_step >>
  round_step >> round_step >> round_step >> round_step >> round_step >>
  PURE_REWRITE_TAC (round_constants :: realTheory.real_ge :: realTheory.REAL_SUB_LZERO ::
    zero_round_control) >>
  PURE_REWRITE_TAC [LET_THM, pairTheory.UNCURRY] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  asm_simp_tac bool_ss [GSYM realTheory.REAL_NOT_LT, realTheory.abs] >>
  simp_tac (bool_ss ++ intReduce.INT_REDUCE_ss ++ wordsLib.WORD_GROUND_ss)
    (zero_round_control @ [round_constants, pairTheory.PAIR, pairTheory.UNCURRY_DEF,
                           pairTheory.FST, pairTheory.SND, normalize_syntax, normalize_first_iteration]) >>
  qmatch_goalsub_abbrev_tac `fp64_round_quantize _ _ normal` >>
  namedCases_on `normal` ["exponent fraction"] >>
  simp_tac (bool_ss ++ intReduce.INT_REDUCE_ss) [pairTheory.FST, pairTheory.SND] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  simp_tac bool_ss [pairTheory.FST, pairTheory.SND] >>
  round_step >> round_step >> round_step >> round_step >>
  round_step >> round_step >> round_step >> round_step >>
  round_step >> round_step >> round_step >> round_step >>
  qpat_x_assum `Abbrev ((exponent,fraction) = _)`
    (assume_tac o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  `1 ≤ fraction ∧ fraction < 2` by
    (qspec_then `abs x` mp_tac FPRound_normalize >>
     `0 < abs x` by simp[] >>
     asm_simp_tac (srw_ss()) [GSYM realTheory.REAL_NOT_LT, realTheory.abs]) >>
  PURE_REWRITE_TAC [biased_exponent, simplify_bias, rounding_power, integerTheory.int_ge,
                    realTheory.real_gt] >>
  qpat_assum `1 ≤ fraction` (fn bound =>
    assume_tac (SIMP_RULE bool_ss [fp64_quantize_int_fields_def, LET_THM, binary_ieeeTheory.rounding_case_def]
      (MATCH_MP (Q.SPECL [`roundTiesToEven`, `(x:real) < 0`, `exponent`, `fraction`]
        fp64_round_quantize_int_fields) bound))) >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [LET_THM]) >>
  qmatch_asmsub_abbrev_tac `UNCURRY _ fields` >>
  namedCases_on `fields` ["biased_result significand"] >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss [pairTheory.UNCURRY_DEF]) >>
  qpat_assum `fp64_round_quantize _ _ _ = _` (fn result =>
    FIRST_ASSUM (fn sign =>
      if aconv (concl sign) ``(x:real) < 0`` orelse
         aconv (concl sign) ``¬((x:real) < 0)``
      then PURE_REWRITE_TAC [SIMP_RULE bool_ss [sign] result] else NO_TAC)) >>
  asm_simp_tac bool_ss [pairTheory.UNCURRY_DEF, pairTheory.pair_case_def] >>
  qmatch_goalsub_abbrev_tac `flr scaled` >>
  `(&Num (intreal$INT_FLOOR scaled):int) = intreal$INT_FLOOR scaled` by
    (qspecl_then [`exponent`, `fraction`] mp_tac fp64_quantize_floor >>
     asm_simp_tac bool_ss [LET_THM, GSYM (Abbr `scaled`)] >>
     strip_tac >> first_assum ACCEPT_TAC) >>
  `(vec_of_bits [integer_access (intreal$INT_FLOOR scaled) 0] : word1) = 1w ⇔ ODD (Num (intreal$INT_FLOOR scaled))` by
    (simp[access_parity] >>
     `0 ≤ intreal$INT_FLOOR scaled` by intLib.ARITH_TAC >>
     `ABS (intreal$INT_FLOOR scaled) = intreal$INT_FLOOR scaled` by simp[] >>
     asm_rewrite_tac[]) >>
  qpat_assum `(vec_of_bits _ : word1) = 1w ⇔ _` (PURE_REWRITE_TAC o single) >>
  qabbrev_tac `err = scaled - real_of_int (intreal$INT_FLOOR scaled)` >>
  `(scaled ≠ real_of_int (intreal$INT_FLOOR scaled)) ⇔ err ≠ 0` by
    simp[Abbr `err`, realTheory.REAL_SUB_0] >>
  pop_assum (PURE_REWRITE_TAC o single) >>
  qpat_x_assum `Abbrev ((biased_result,significand) = _)`
    (assume_tac o SIMP_RULE bool_ss [EVAL ``(2:num) ** 52``, EVAL ``(2:num) ** 53``] o SYM o
      REWRITE_RULE [markerTheory.Abbrev_def]) >>
  `0 ≤ (if exponent + 1023 < 0 then 0 else exponent + 1023:int)` by
    (COND_CASES_TAC >> intLib.ARITH_TAC) >>
  `0 ≤ intreal$INT_FLOOR scaled` by
    (qpat_assum `(&Num z:int) = z` (PURE_ONCE_REWRITE_TAC o single o SYM) >>
     simp[]) >>
  `0 ≤ biased_result ∧ 0 ≤ significand` by
    (irule rounding_fields_nonnegative >>
     qexistsl_tac [`if exponent + 1023 < 0 then 0 else exponent + 1023`,
                    `1 / 2 < err ∨ err = 1 / 2 ∧ ODD (Num (intreal$INT_FLOOR scaled))`,
                    `intreal$INT_FLOOR scaled`] >>
     asm_rewrite_tac[]) >>
  PURE_REWRITE_TAC [pairTheory.FST, pairTheory.SND, EVAL ``fdiv_int 9007199254740992 2``] >>
  qpat_assum `_ = (biased_result,significand)` (PURE_REWRITE_TAC o single) >>
  simp_tac bool_ss [pairTheory.FST, pairTheory.SND] >>
  Cases_on `err = 0` >>
  Cases_on `(if exponent + 1023 < 0 then 0 else exponent + 1023) = 0` >>
  Cases_on `2047 ≤ biased_result` >>
  qpat_x_assum `(if _ then _ else _) = (biased_result,significand)` mp_tac >>
  asm_simp_tac bool_ss [pairTheory.PAIR_EQ, EVAL ``(1:real) / 2 < 0``,
                         EVAL ``(0:real) = 1 / 2``] >>
  strip_tac >>
  asm_simp_tac bool_ss [pairTheory.pair_case_def, pairTheory.UNCURRY_DEF,
    EVAL ``(1:real) / 2 < 0``, EVAL ``(0:real) = 1 / 2``] >>
  asm_simp_tac bool_ss [round_pack_fields, EVAL ``(2047:int) ≤ 0``] >>
  asm_simp_tac bool_ss [fp_exception_sticky, fpsr_sticky_mode, aarch64_sticky,
                           fpsr_sticky_return, TypeBase.case_def_of ``:FPExc``] >>
  round_step >> round_step >> round_step >> round_step >>
  round_step >> round_step >> round_step >> round_step >>
  asm_simp_tac bool_ss [fp_exception_sticky, fpsr_sticky_mode, aarch64_sticky,
                           fpsr_sticky_return, TypeBase.case_def_of ``:FPExc``] >>
  round_step >> round_step >> round_step >> round_step >>
  asm_simp_tac bool_ss [fp_exception_sticky, fpsr_sticky_mode, aarch64_sticky,
    fpsr_sticky_or, fpsr_sticky_zero, TypeBase.case_def_of ``:FPExc``] >>
  asm_simp_tac bool_ss [pairTheory.FST, pairTheory.SND] >>
  round_step >> round_step >> round_step >> round_step >>
  asm_simp_tac bool_ss [fp_exception_sticky, fpsr_sticky_mode, aarch64_sticky,
    TypeBase.case_def_of ``:FPExc``] >>
  round_step >> round_step >> round_step >> round_step >>
  round_step >> round_step >> round_step >> round_step >>
  asm_simp_tac (bool_ss ++ wordsLib.WORD_GROUND_ss) [
    fpsr_sticky_or, fpsr_sticky_zero, wordsTheory.WORD_OR_CLAUSES,
    EVAL ``((4w:word64) || 16w)``,
    EVAL ``((8w:word64) || 16w)``,
    EVAL ``(((8w:word64) || 4w) || 16w)``] >>
  simp_tac (srw_ss() ++ wordsLib.WORD_GROUND_ss) [machine_ieeeTheory.float_to_fp64_def]
QED

Theorem fp_round64_nearest:
  x ≠ 0 ∧
  HaveAltFP () a = {(Value F,a)} ∧
  (PSTATE_ref.read_from a.regstate).ProcState_nRW = 0w ∧
  HaveAArch64 () a = {(Value T,a)} ∧
  (float_round_with_flags roundTiesToEven (x < 0) x : flags # (52,11) float) =
    (ieee,fp) ⇒
  (FPRound__1 x <|FPCRType_bits := 0w|> FPRounding_TIEEVEN 64 a :
    (word64,exception) state_result # regstate sequential_state -> bool) =
    {(Value (float_to_fp64 fp),
      fpsr_sticky ((if ieee.Underflow_BeforeRounding then 8w else 0w) ||
                   (if ieee.Overflow then 4w else 0w) ||
                   (if ieee.Precision then 16w else 0w)) a)}
Proof
  strip_tac >>
  drule_all_then (PURE_ONCE_REWRITE_TAC o single) fp_round_algorithm >>
  simp_tac bool_ss [fpsr_sticky_return] >>
  qmatch_goalsub_abbrev_tac `fp64_round_quantize _ _ normalized` >>
  namedCases_on `normalized` ["exponent fraction"] >>
  `0 < abs x` by simp[] >>
  `1 ≤ fraction ∧ fraction < 2 ∧ abs x = fraction * fp64_pow2 exponent` by
    (qspec_then `abs x` mp_tac FPRound_normalize >>
     asm_simp_tac bool_ss [rounding_power] >>
     qpat_assum `Abbrev ((exponent,fraction) = _)`
       (PURE_ONCE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     simp[]) >>
  `(if x < 0 then -(fraction * fp64_pow2 exponent) else fraction * fp64_pow2 exponent) = x` by
    (qpat_x_assum `abs (x:real) = fraction * fp64_pow2 exponent` (PURE_REWRITE_TAC o single o SYM) >>
     Cases_on `x < 0` >>
     asm_simp_tac bool_ss [realTheory.abs, GSYM realTheory.REAL_NOT_LT, realTheory.REAL_NEG_NEG]) >>
  qspecl_then [`(x:real) < 0`, `exponent`, `fraction`] mp_tac fp64_round_quantize_nearest_flags >>
  asm_simp_tac bool_ss [fp64_nearest_result_def, LET_THM, pairTheory.UNCURRY_DEF, pairTheory.pair_case_def] >>
  disch_then (PURE_ONCE_REWRITE_TAC o single) >>
  simp_tac bool_ss [pairTheory.UNCURRY_DEF, pairTheory.pair_case_def, fpsr_sticky_return]
QED
