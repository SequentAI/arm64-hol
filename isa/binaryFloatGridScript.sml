(* Copyright (c) 2026, Sequent Inc. SPDX-License-Identifier: BSD-3-Clause.
   From SequentAI/x86-hol at 4f90811e3f499e3300e3a76cf18cd26dcb3194c7. *)
Theory binaryFloatGrid
Ancestors arithmetic words real binary_ieee cv_std binary64RoundProof
Libs cv_transLib wordsLib realLib

Definition float_grid_magnitude_def:
  float_grid_magnitude fraction_bits code =
    let exponent = code DIV 2 ** fraction_bits in
    if exponent = 0 then code
    else (2 ** fraction_bits + code MOD 2 ** fraction_bits) * 2 ** (exponent - 1)
End

Definition float_grid_bracket_def:
  float_grid_bracket fraction_bits 0 numerator denominator lo hi = lo ∧
  float_grid_bracket fraction_bits (SUC steps) numerator denominator lo hi =
    if hi ≤ lo + 1 then lo else
    let middle = (lo + hi) DIV 2 in
    if float_grid_magnitude fraction_bits middle * denominator ≤ numerator then
      float_grid_bracket fraction_bits steps numerator denominator middle hi
    else float_grid_bracket fraction_bits steps numerator denominator lo middle
End

Definition float_grid_sqrt_bracket_def:
  float_grid_sqrt_bracket fraction_bits 0 target lo hi = lo ∧
  float_grid_sqrt_bracket fraction_bits (SUC steps) target lo hi =
    if hi ≤ lo + 1 then lo else
    let middle = (lo + hi) DIV 2 in
    let magnitude = float_grid_magnitude fraction_bits middle in
    if magnitude * magnitude ≤ target then
      float_grid_sqrt_bracket fraction_bits steps target middle hi
    else float_grid_sqrt_bracket fraction_bits steps target lo middle
End

Theorem float_grid_bracket_correct:
  !fraction_bits steps n d lo hi.
    lo < hi /\ hi - lo <= 2 ** steps /\
    float_grid_magnitude fraction_bits lo * d <= n /\ n < float_grid_magnitude fraction_bits hi * d ==>
    lo <= float_grid_bracket fraction_bits steps n d lo hi /\
    float_grid_bracket fraction_bits steps n d lo hi < hi /\
    float_grid_magnitude fraction_bits (float_grid_bracket fraction_bits steps n d lo hi) * d <= n /\
    n < float_grid_magnitude fraction_bits (float_grid_bracket fraction_bits steps n d lo hi + 1) * d
Proof
  gen_tac >> Induct_on `steps`
  >- (rpt strip_tac >>
      `hi = lo + 1` by (gvs[] >> decide_tac) >>
      gvs[float_grid_bracket_def]) >>
  rpt gen_tac >> strip_tac >>
  Cases_on `hi <= lo + 1`
  >- (`hi = lo + 1` by decide_tac >> gvs[float_grid_bracket_def]) >>
  `lo < (hi + lo) DIV 2 /\ (hi + lo) DIV 2 < hi /\
   (hi + lo) DIV 2 - lo <= 2 ** steps /\
   hi - (hi + lo) DIV 2 <= 2 ** steps` by
    (qpat_x_assum `!n d lo hi. _` kall_tac >>
     qpat_x_assum `float_grid_magnitude fraction_bits lo * d <= n` kall_tac >>
     qpat_x_assum `n < float_grid_magnitude fraction_bits hi * d` kall_tac >>
     gvs[arithmeticTheory.EXP] >> intLib.COOPER_TAC) >>
  simp[float_grid_bracket_def] >>
  IF_CASES_TAC
  >- (first_x_assum (qspecl_then [`n`, `d`, `(hi + lo) DIV 2`, `hi`] mp_tac) >>
      simp[] >> strip_tac >> gvs[] >> decide_tac) >>
  first_x_assum (qspecl_then [`n`, `d`, `lo`, `(hi + lo) DIV 2`] mp_tac) >>
  simp[] >> strip_tac >> gvs[] >> decide_tac
QED

Theorem float_grid_sqrt_bracket_correct:
  !fraction_bits steps target lo hi k.
    lo < hi /\ hi - lo <= 2 ** steps /\
    float_grid_magnitude fraction_bits lo * float_grid_magnitude fraction_bits lo <= target /\
    target < float_grid_magnitude fraction_bits hi * float_grid_magnitude fraction_bits hi /\
    k = float_grid_sqrt_bracket fraction_bits steps target lo hi ==>
    lo <= k /\ k < hi /\
    float_grid_magnitude fraction_bits k * float_grid_magnitude fraction_bits k <= target /\
    target < float_grid_magnitude fraction_bits (k + 1) * float_grid_magnitude fraction_bits (k + 1)
Proof
  gen_tac >> Induct_on `steps`
  >- (rpt strip_tac >>
      `hi = lo + 1` by (gvs[] >> decide_tac) >>
      gvs[float_grid_sqrt_bracket_def]) >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  Cases_on `hi <= lo + 1`
  >- (`hi = lo + 1` by decide_tac >> gvs[float_grid_sqrt_bracket_def]) >>
  `lo < (hi + lo) DIV 2 /\ (hi + lo) DIV 2 < hi /\
   (hi + lo) DIV 2 - lo <= 2 ** steps /\
   hi - (hi + lo) DIV 2 <= 2 ** steps` by
    (qpat_x_assum `!target lo hi. _` kall_tac >>
     qpat_x_assum `(float_grid_magnitude fraction_bits lo) ** 2 <= target` kall_tac >>
     qpat_x_assum `target < (float_grid_magnitude fraction_bits hi) ** 2` kall_tac >>
     gvs[arithmeticTheory.EXP] >> intLib.COOPER_TAC) >>
  simp[float_grid_sqrt_bracket_def] >>
  IF_CASES_TAC
  >- (first_x_assum (qspecl_then
        [`target`, `(hi + lo) DIV 2`, `hi`] mp_tac) >>
      simp[] >> strip_tac >> gvs[] >> decide_tac) >>
  first_x_assum (qspecl_then
    [`target`, `lo`, `(hi + lo) DIV 2`] mp_tac) >>
  simp[] >> strip_tac >> gvs[] >> decide_tac
QED

Theorem float_grid_magnitude_adjacent[local]:
  !c. float_grid_magnitude fraction_bits c < float_grid_magnitude fraction_bits (SUC c)
Proof
  gen_tac >>
  qabbrev_tac `q = c DIV 2 ** fraction_bits` >>
  qabbrev_tac `r = c MOD 2 ** fraction_bits` >>
  `r < 2 ** fraction_bits /\ c = q * 2 ** fraction_bits + r` by
    (simp[Abbr `q`, Abbr `r`, DIVISION]) >>
  Cases_on `SUC r < 2 ** fraction_bits`
  >- (`SUC c DIV 2 ** fraction_bits = q /\ SUC c MOD 2 ** fraction_bits = SUC r` by
        (conj_tac
         >- (irule DIV_UNIQUE >> qexists_tac `SUC r` >> simp[])
         >> irule MOD_UNIQUE >> qexists_tac `q` >> simp[]) >>
      simp[float_grid_magnitude_def] >>
      Cases_on `q = 0` >> simp[]) >>
  `SUC r = 2 ** fraction_bits` by decide_tac >>
  `SUC c = SUC q * 2 ** fraction_bits` by
    gvs[ADD1, LEFT_ADD_DISTRIB] >>
  `SUC c DIV 2 ** fraction_bits = SUC q` by simp[MULT_DIV] >>
  `SUC c MOD 2 ** fraction_bits = 0` by simp[] >>
  simp[float_grid_magnitude_def] >>
  Cases_on `q`
  >- ASM_SIMP_TAC bool_ss [COND_CLAUSES, EXP, MULT_CLAUSES] >>
  ASM_SIMP_TAC bool_ss [SUC_NOT_ZERO, COND_CLAUSES, SUC_SUB1, EXP, MULT_ASSOC,
                        LT_MULT_RCANCEL, ZERO_LT_EXP] >>
  decide_tac
QED

Theorem float_grid_magnitude_strict_mono:
  a < b ==>
  float_grid_magnitude fraction_bits a < float_grid_magnitude fraction_bits b
Proof
  strip_tac >> irule STRICTLY_INCREASING_TC >>
  simp[float_grid_magnitude_adjacent]
QED

Definition float_grid_sqrt_code_def:
  float_grid_sqrt_code fraction_bits m target lo =
    let l = float_grid_magnitude fraction_bits lo;
        midpoint = l + float_grid_magnitude fraction_bits (lo + 1)
    in if m = roundTiesToEven then
         if 4 * target < midpoint * midpoint ∨
            (4 * target = midpoint * midpoint ∧ EVEN lo) then lo else lo + 1
       else if m = roundTowardPositive ∧ l * l < target then lo + 1 else lo
End

val _ = List.app cv_auto_trans
  [float_grid_magnitude_def, float_grid_bracket_def, float_grid_sqrt_bracket_def,
   round_away_def, float_grid_sqrt_code_def, clear_flags_def];

Theorem fp_is_nan_bits[cv_inline]:
  float_is_nan x ⇔ x.Exponent = UINT_MAXw ∧ x.Significand ≠ 0w
Proof
  rw[float_is_nan_def, float_value_def]
QED

Theorem fp_is_infinite_bits[cv_inline]:
  float_is_infinite x ⇔ x.Exponent = UINT_MAXw ∧ x.Significand = 0w
Proof
  rw[float_is_infinite_def, float_value_def]
QED

Theorem fp_is_zero_bits[cv_inline] = float_is_zero
Theorem fp_is_subnormal_bits[cv_inline] = float_is_subnormal_def
Theorem fp_is_signalling_bits[cv_inline] = float_is_signalling_def

Definition fp_magnitude_lt_def:
  fp_magnitude_lt (a:('t,'w) float) b ⇔
    if a.Exponent = b.Exponent then a.Significand <₊ b.Significand
    else a.Exponent <₊ b.Exponent
End

Theorem fp_magnitude_lt_real:
  abs (float_to_real a) < abs (float_to_real b) ⇔ fp_magnitude_lt a b
Proof
  Cases_on `a.Exponent = b.Exponent`
  >- (simp[fp_magnitude_lt_def, float_to_real_def, abs_float_value,
           ABS_MUL, iffRL ABS_REFL, REAL_LE_ADD, REAL_LE_DIV, REAL_LT_DIV,
           REAL_LT_LMUL, REAL_LT_RDIV, WORD_LO] >>
      rw[] >> simp[ABS_MUL, iffRL ABS_REFL, REAL_LE_ADD, REAL_LE_DIV,
                   REAL_LT_DIV, REAL_LT_LMUL, REAL_LT_RDIV]) >>
  simp[fp_magnitude_lt_def] >>
  `abs (float_to_real a) ≠ abs (float_to_real b)` by
    (once_rewrite_tac[GSYM float_to_real_float_abs] >>
     PURE_REWRITE_TAC[float_to_real_eq] >> simp[float_is_zero] >>
     strip_tac >> gvs[] >>
     metis_tac[float_abs_Exponent]) >>
  metis_tac[Exponent_monotone, REAL_LT_TOTAL, WORD_LOWER_OR_EQ,
            WORD_NOT_LOWER_EQUAL]
QED

Triviality fp_real_signed:
  float_to_real f =
    if f.Sign = 1w then -abs (float_to_real f) else abs (float_to_real f)
Proof
  Cases_on `f.Sign = 1w` >> simp[]
  >- (`float_negate (float_abs f) = f` by
        simp[float_negate_def, float_abs_def, float_component_equality] >>
      metis_tac[float_to_real_negate, float_to_real_float_abs]) >>
  `f.Sign = 0w` by metis_tac[WORD_DECIDE ``(s:word1) ≠ 1w ⇔ s = 0w``] >>
  `float_abs f = f` by simp[float_abs_def, float_component_equality] >>
  metis_tac[float_to_real_float_abs, ABS_POS]
QED

Definition fp_real_lt_def:
  fp_real_lt (a:('t,'w) float) b ⇔
    if a.Sign = b.Sign then
      if a.Sign = 1w then fp_magnitude_lt b a else fp_magnitude_lt a b
    else a.Sign = 1w ∧ ¬(float_is_zero a ∧ float_is_zero b)
End

Triviality fp_real_lt_correct:
  float_to_real a < float_to_real b ⇔ fp_real_lt a b
Proof
  once_rewrite_tac[fp_real_signed] >>
  Cases_on `a.Sign = b.Sign` >>
  Cases_on `a.Sign = 1w` >>
  Cases_on `b.Sign = 1w` >>
  gvs[fp_real_lt_def, fp_magnitude_lt_real] >>
  metis_tac[WORD_DECIDE ``(s:word1) ≠ 1w ⇔ s = 0w``,
    REAL_ARITH ``0r ≤ a ∧ 0r ≤ b ⇒ (-a < b ⇔ ¬(a = 0 ∧ b = 0))``,
    REAL_ARITH ``0r ≤ a ∧ 0r ≤ b ⇒ ¬(a < -b)``, ABS_POS, ABS_ZERO, float_is_zero_to_real]
QED

Theorem fp_compare_bits[cv_inline]:
  float_compare a b =
    if float_is_nan a ∨ float_is_nan b then UN
    else if float_is_infinite a then
      if float_is_infinite b ∧ a.Sign = b.Sign then EQ
      else if a.Sign = 1w then LT else GT
    else if float_is_infinite b then if b.Sign = 1w then GT else LT
    else if fp_real_lt a b then LT
    else if a = b ∨ (float_is_zero a ∧ float_is_zero b) then EQ else GT
Proof
  Cases_on `a.Exponent = UINT_MAXw` >>
  Cases_on `b.Exponent = UINT_MAXw` >>
  Cases_on `a.Significand = 0w` >>
  Cases_on `b.Significand = 0w` >>
  gvs[float_compare_def, float_value_def, fp_is_nan_bits, fp_is_infinite_bits,
      fp_real_lt_correct, float_to_real_eq] >> rw[] >> gvs[]
QED

Theorem fp_magnitude_lt_cv[cv_inline] = fp_magnitude_lt_def
Theorem fp_real_lt_cv[cv_inline] = fp_real_lt_def
