(* Adapted from HOL4 examples/l3-machine-code/arm8/asl-equiv/
   l3_equivalenceProofScript.sml at 1a094da2. See LICENSE.HOL4. *)
Theory aslFpQuantize
Ancestors binary64RoundProof machine_ieee binary_ieeeProps bitstring words real intreal
Libs BasicProvers dep_rewrite wordsLib intLib RealField

val _ = Parse.temp_remove_ovl_mapping "mantissa"
  {Name = "mantissa", Thy = "binary_ieeeProps"};
val _ = diminish_srw_ss ["REAL_REDUCE", "RMULCANON", "RMULRELNORM"];

Triviality nearest_even_error_bound:
  !lower : int. !error : real. !tie_up.
    0 <= error /\ error < 1 ==>
    abs (real_of_int (if 1 / 2 < error \/ error = 1 / 2 /\ tie_up then lower + 1 else lower) - (real_of_int lower + error)) <= 1 / 2 /\
    (abs (real_of_int (if 1 / 2 < error \/ error = 1 / 2 /\ tie_up then lower + 1 else lower) - (real_of_int lower + error)) = 1 / 2 ==>
     error = 1 / 2)
Proof
  qx_genl_tac [`lower`, `error`, `tie_up`]
  \\ strip_tac
  \\ Cases_on `1 / 2 < error \/ error = 1 / 2 /\ tie_up`
  \\ asm_simp_tac std_ss
       [LET_THM, intrealTheory.real_of_int_add, intrealTheory.real_of_int_num]
  >- (
    `0 <= 1 - error` by RealField.REAL_ASM_ARITH_TAC
    \\ asm_simp_tac std_ss
         [REAL_ARITH ``(a : real) + 1 - (a + b) = 1 - b``, realTheory.abs]
    \\ RealField.REAL_ASM_ARITH_TAC)
  \\ `error <= 1 / 2` by (
    qpat_x_assum `~(1 / 2 < error ∨ _)` mp_tac >>
    simp[DE_MORGAN_THM, realTheory.REAL_NOT_LT]) >>
  asm_simp_tac std_ss
    [REAL_ARITH ``(a : real) - (a + b) = -b``, realTheory.ABS_NEG] >>
  asm_simp_tac std_ss [realTheory.abs]
QED

Definition fp64_pow2_def:
  fp64_pow2 (exponent : int) =
    if 0 <= exponent then (2 : real) pow Num exponent
    else inv (2 pow Num (-exponent))
End

Definition fp64_round_quantize_def:
  fp64_round_quantize mode negative (exponent : int, mantissa : real) =
    let biased = if exponent + 1023 < 0 then 0 else exponent + 1023 in
    let scaled = if biased = 0 then
        mantissa / fp64_pow2 (-1022 - exponent) else mantissa in
    let lower = Num (flr (scaled * 2 pow 52)) in
    let error = scaled * 2 pow 52 - &lower in
    let round_up =
      case mode of
        roundTiesToEven => 1 / 2 < error ∨ error = 1 / 2 ∧ ODD lower
      | roundTowardPositive => error <> 0 ∧ ~negative
      | roundTowardNegative => error <> 0 ∧ negative
      | roundTowardZero => F in
    let to_infinity = (mode = roundTiesToEven ∨
      mode = roundTowardPositive ∧ ~negative ∨
      mode = roundTowardNegative ∧ negative) in
    let rounded = if round_up then SUC lower else lower in
    let biased = if round_up ∧ rounded = 2 ** 52 then 1 else biased in
    let (biased, rounded) =
      if round_up ∧ rounded = 2 ** 53 then (biased + 1, 2 ** 52)
      else (biased, rounded) in
    let overflow = (2047 <= biased) in
    let sign = if negative then (1w : word1) else 0w in
    let result =
      if overflow then
        machine_ieee$float_to_fp64
          <| Sign := sign;
             Exponent := if to_infinity then 2047w else 2046w;
             Significand := if to_infinity then 0w else -1w |>
      else
        machine_ieee$float_to_fp64
          <| Sign := sign; Exponent := n2w (Num biased);
             Significand := n2w rounded |> in
    (exponent < -1022 ∧ error <> 0, overflow, error <> 0 ∨ overflow, result)
End

Theorem fp64_pow2_of_num:
  !n. fp64_pow2 (&n) = (2 : real) pow n
Proof
  simp [fp64_pow2_def]
QED

Theorem fp64_pow2_neg_of_num:
  !n. fp64_pow2 (-&n) = inv ((2 : real) pow n)
Proof
  qx_gen_tac `n`
  \\ namedCases_on `n` ["", "previous"]
  \\ simp [fp64_pow2_def, realTheory.pow, realTheory.REAL_INV1]
QED

Triviality fp64_pow2_positive:
  !exponent. 0 < fp64_pow2 exponent
Proof
  qx_gen_tac `exponent`
  \\ qspec_then `exponent` strip_assume_tac integerTheory.INT_NUM_CASES
  \\ gvs [fp64_pow2_def, realTheory.REAL_POW_LT,
          realTheory.REAL_LT_INV_EQ, realTheory.pow]
QED

Triviality fp64_pow2_successor:
  !exponent. fp64_pow2 (exponent + 1) = 2 * fp64_pow2 exponent
Proof
  qx_gen_tac `exponent`
  \\ qspec_then `exponent` strip_assume_tac integerTheory.INT_NUM_CASES
  \\ gvs [fp64_pow2_of_num, fp64_pow2_neg_of_num,
          integerTheory.INT_ADD, GSYM arithmeticTheory.ADD1, realTheory.pow]
  \\ rename1 `fp64_pow2 (-&index + 1)`
  \\ namedCases_on `index` ["", "previous"] >- fs []
  \\ `(-&SUC previous + 1 : int) = -&previous` by (
    simp [arithmeticTheory.ADD1, GSYM integerTheory.INT_ADD]
    \\ intLib.ARITH_TAC)
  \\ simp [fp64_pow2_neg_of_num, realTheory.pow, realTheory.REAL_INV_MUL,
           realTheory.REAL_MUL_ASSOC, realTheory.REAL_MUL_RINV]
QED

Triviality fp64_pow2_add_nat:
  !n exponent.
    fp64_pow2 (exponent + &n) = fp64_pow2 exponent * 2 pow n
Proof
  Induct
  \\ gen_tac
  \\ simp [integerTheory.INT, integerTheory.INT_ADD_ASSOC,
           fp64_pow2_successor, realTheory.pow]
  \\ RealField.REAL_ARITH_TAC
QED

Triviality fp64_pow2_monotone:
  !left right. left <= right ==> fp64_pow2 left <= fp64_pow2 right
Proof
  qx_genl_tac [`left`, `right`]
  \\ strip_tac
  \\ Q.SUBGOAL_THEN `?distance. right = left + &distance`
       (qx_choose_then `distance` strip_assume_tac)
  >- (
    qexists_tac `Num (right - left)`
    \\ `0 <= right - left` by intLib.ARITH_TAC
    \\ `(&Num (right - left) : int) = right - left` by simp []
    \\ intLib.ARITH_TAC)
  \\ gvs [fp64_pow2_add_nat]
  \\ `0 < fp64_pow2 left` by simp [fp64_pow2_positive]
  \\ `1 <= (2 : real) pow distance` by simp [realTheory.REAL_POW_LE_1]
  \\ qspecl_then [`fp64_pow2 left`, `1`, `(2 : real) pow distance`]
       mp_tac realTheory.REAL_LE_LMUL
  \\ asm_simp_tac std_ss [realTheory.REAL_MUL_RID]
QED

Triviality normalized_pow2_threshold:
  !exponent mantissa bound.
    1 <= mantissa /\ mantissa < 2 ==>
    (mantissa * fp64_pow2 exponent < fp64_pow2 bound <=> exponent < bound)
Proof
  qx_genl_tac [`exponent`, `mantissa`, `bound`]
  \\ strip_tac
  \\ `0 < fp64_pow2 exponent` by simp [fp64_pow2_positive]
  \\ `0 <= fp64_pow2 exponent` by (irule realTheory.REAL_LT_IMP_LE \\ simp [])
  \\ Cases_on `exponent < bound`
  >- (
    simp []
    \\ irule realTheory.REAL_LTE_TRANS
    \\ qexists_tac `fp64_pow2 (exponent + 1)`
    \\ conj_tac
    >- (
      simp_tac std_ss [fp64_pow2_successor]
      \\ qspecl_then [`mantissa`, `2`, `fp64_pow2 exponent`]
           mp_tac realTheory.REAL_LT_RMUL_IMP
      \\ asm_simp_tac std_ss [])
    \\ irule fp64_pow2_monotone
    \\ intLib.ARITH_TAC)
  \\ asm_simp_tac std_ss [realTheory.REAL_NOT_LT]
  \\ irule realTheory.REAL_LE_TRANS
  \\ qexists_tac `fp64_pow2 exponent`
  \\ conj_tac
  >- (irule fp64_pow2_monotone \\ intLib.ARITH_TAC)
  \\ qspecl_then [`fp64_pow2 exponent`, `1`, `mantissa`]
       mp_tac realTheory.REAL_LE_RMUL_IMP
  \\ asm_simp_tac std_ss [realTheory.REAL_MUL_LID]
QED

Triviality nonnegative_floor_nat:
  ∀scaled : real. 0 <= scaled ⇒
    0 <= intreal$INT_FLOOR scaled ∧
    (&Num (flr scaled) : int) = flr scaled ∧
    (&Num (flr scaled) : real) = real_of_int (flr scaled)
Proof
  qx_gen_tac `scaled` >> strip_tac >>
  drule intrealTheory.INT_NUM_FLOOR >>
  disch_then (fn floor_equation => rewrite_tac [GSYM floor_equation]) >>
  simp[intrealTheory.real_of_int_num]
QED

Triviality fp64_round_carry_int_nat:
  ∀biased : int. ∀lower : int. ∀increment.
    0 <= lower ⇒
    (if increment then
       if lower + 1 = &(2 ** 53) then (biased + 1, &(2 ** 52))
       else (if lower + 1 = &(2 ** 52) then 1 else biased, lower + 1)
     else (biased, lower)) =
    (if increment ∧ (if increment then SUC (Num lower) else Num lower) = 2 ** 53 then
       ((if increment ∧ (if increment then SUC (Num lower) else Num lower) = 2 ** 52 then 1 else biased) + 1, &(2 ** 52))
     else ((if increment ∧ (if increment then SUC (Num lower) else Num lower) = 2 ** 52 then 1 else biased), &(if increment then SUC (Num lower) else Num lower)))
Proof
  qx_genl_tac [`biased`, `lower`, `increment`] >> strip_tac >>
  Q.SUBGOAL_THEN `∃natural. lower = &natural`
    (qx_choose_then `natural` assume_tac)
  >- (qexists_tac `Num lower` >> simp[]) >>
  gvs[] >>
  Cases_on `increment` >>
  simp[LET_THM, arithmeticTheory.ADD1] >>
  simp_tac std_ss [integerTheory.INT_ADD, integerTheory.INT_INJ]
QED

Theorem fp64_quantize_floor:
  ∀exponent mantissa.
    1 <= mantissa ⇒
    0 < ((if (if exponent + 1023 < 0 then 0 else exponent + 1023) = 0 then mantissa / fp64_pow2 (-1022 - exponent) else mantissa) * 2 pow 52) ∧
    (&(Num (flr ((if (if exponent + 1023 < 0 then 0 else exponent + 1023) = 0 then mantissa / fp64_pow2 (-1022 - exponent) else mantissa) * 2 pow 52))) : int) = flr ((if (if exponent + 1023 < 0 then 0 else exponent + 1023) = 0 then mantissa / fp64_pow2 (-1022 - exponent) else mantissa) * 2 pow 52) ∧
    (&(Num (flr ((if (if exponent + 1023 < 0 then 0 else exponent + 1023) = 0 then mantissa / fp64_pow2 (-1022 - exponent) else mantissa) * 2 pow 52))) : real) = real_of_int (flr ((if (if exponent + 1023 < 0 then 0 else exponent + 1023) = 0 then mantissa / fp64_pow2 (-1022 - exponent) else mantissa) * 2 pow 52)) ∧
    0 <= ((if (if exponent + 1023 < 0 then 0 else exponent + 1023) = 0 then mantissa / fp64_pow2 (-1022 - exponent) else mantissa) * 2 pow 52) - &(Num (flr ((if (if exponent + 1023 < 0 then 0 else exponent + 1023) = 0 then mantissa / fp64_pow2 (-1022 - exponent) else mantissa) * 2 pow 52))) ∧ ((if (if exponent + 1023 < 0 then 0 else exponent + 1023) = 0 then mantissa / fp64_pow2 (-1022 - exponent) else mantissa) * 2 pow 52) - &(Num (flr ((if (if exponent + 1023 < 0 then 0 else exponent + 1023) = 0 then mantissa / fp64_pow2 (-1022 - exponent) else mantissa) * 2 pow 52))) < 1
Proof
  qx_genl_tac [`exponent`, `mantissa`] >> strip_tac >>
  `0 < mantissa` by RealField.REAL_ASM_ARITH_TAC >>
  simp_tac std_ss [LET_THM] >>
  qmatch_goalsub_abbrev_tac `flr scaled` >>
  `0 < scaled` by (
    simp_tac std_ss [Abbr `scaled`] >>
    irule realTheory.REAL_LT_MUL >>
    simp_tac std_ss [realTheory.REAL_POW_LT, EVAL ``(0 : real) < 2``] >>
    Cases_on `(if exponent + 1023 < 0 then 0 else exponent + 1023) = 0` >>
    simp[realTheory.REAL_LT_DIV, fp64_pow2_positive]) >>
  `0 <= scaled` by RealField.REAL_ASM_ARITH_TAC >>
  drule nonnegative_floor_nat >> strip_tac >>
  qspec_then `scaled` mp_tac intrealTheory.INT_FLOOR_BOUNDS >>
  asm_simp_tac std_ss
    [intrealTheory.real_of_int_add, intrealTheory.real_of_int_num] >>
  RealField.REAL_ARITH_TAC
QED

Definition fp64_quantize_int_fields_def:
  fp64_quantize_int_fields mode negative exponent mantissa =
    let biased = if exponent + 1023 < 0 then 0 else exponent + 1023 in
    let scaled =
      (if biased = 0 then mantissa / fp64_pow2 (-1022 - exponent)
       else mantissa) * 2 pow 52 in
    let lower : int = flr scaled in
    let error = scaled - real_of_int lower in
    let increment = case mode of
      roundTiesToEven => 1 / 2 < error ∨ error = 1 / 2 ∧ ODD (Num lower)
    | roundTowardPositive => error <> 0 ∧ ¬negative
    | roundTowardNegative => error <> 0 ∧ negative
    | roundTowardZero => F in
    let to_infinity =
      (mode = roundTiesToEven ∨ mode = roundTowardPositive ∧ ¬negative ∨
       mode = roundTowardNegative ∧ negative) in
    let (result_exponent, result_mantissa) =
      if increment then
        if lower + 1 = &(2 ** 53) then (biased + 1, &(2 ** 52))
        else (if lower + 1 = &(2 ** 52) then 1 else biased, lower + 1)
      else (biased, lower) in
    let overflow = (2047 <= result_exponent) in
    let sign = if negative then (1w : word1) else 0w in
    let result =
      if overflow then
        float_to_fp64
          <|Sign := sign; Exponent := if to_infinity then 2047w else 2046w;
            Significand := if to_infinity then 0w else -1w|>
      else
        float_to_fp64
          <|Sign := sign; Exponent := n2w (Num result_exponent);
            Significand := n2w (Num result_mantissa)|> in
    (biased = 0 ∧ error <> 0, overflow, error <> 0 ∨ overflow, result)
End

Theorem fp64_round_quantize_int_fields:
  ∀mode negative exponent mantissa.
    1 <= mantissa ⇒
    fp64_round_quantize mode negative (exponent, mantissa) =
      fp64_quantize_int_fields mode negative exponent mantissa
Proof
  qx_genl_tac [`mode`, `negative`, `exponent`, `mantissa`] >> strip_tac >>
  simp_tac std_ss [fp64_quantize_int_fields_def, LET_THM] >>
  qmatch_goalsub_abbrev_tac `flr scaled` >>
  qmatch_goalsub_abbrev_tac `if increment then _ else (_, flr scaled)` >>
  `0 < scaled ∧
   (&Num (flr scaled) : int) = flr scaled ∧
   (&Num (flr scaled) : real) = real_of_int (flr scaled) ∧
   0 <= scaled - &Num (flr scaled) ∧ scaled - &Num (flr scaled) < 1` by (
    qspecl_then [`exponent`, `mantissa`] mp_tac fp64_quantize_floor >>
    simp[LET_THM, Abbr `scaled`]) >>
  `0 <= intreal$INT_FLOOR scaled` by (
    qpat_x_assum `(&Num (flr scaled) : int) = flr scaled`
      (fn floor_cast => once_rewrite_tac [GSYM floor_cast]) >>
    simp[]) >>
  qspecl_then
    [`if exponent + 1023 < 0 then 0 else exponent + 1023`,
     `flr scaled`, `increment`] mp_tac fp64_round_carry_int_nat >>
  asm_simp_tac std_ss
    [LET_THM, EVAL ``(2 : num) ** 52``, EVAL ``(2 : num) ** 53``] >>
  disch_then SUBST1_TAC >>
  qpat_x_assum `Abbrev (scaled = _)`
    (assume_tac o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_x_assum `Abbrev (increment ⇔ _)`
    (assume_tac o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  asm_simp_tac std_ss [fp64_round_quantize_def, LET_THM] >>
  `((if exponent + 1023 < 0 then 0 else exponent + 1023) = 0) ⇔
    exponent < -1022` by (
    Cases_on `exponent + 1023 < 0` >>
    simp[] >> intLib.ARITH_TAC) >>
  Cases_on `increment` >>
  asm_simp_tac std_ss [LET_THM] >>
  simp[LET_THM] >>
  Cases_on `SUC (Num (flr scaled)) = 2 ** 53` >>
  fs[LET_THM]
QED

Triviality normal_float_value_positive:
  !exponent significand.
    0 < exponent /\ exponent < 2047 /\
    2 ** 52 <= significand /\ significand < 2 ** 53 ==>
    float_value
      (<|Sign := 0w; Exponent := n2w exponent;
         Significand := n2w significand|> : (52, 11) float) =
    Float (&significand * (2 pow exponent / 2 pow 1075))
Proof
  qx_genl_tac [`exponent`, `significand`]
  \\ strip_tac
  \\ `exponent < 2048 /\ exponent <> 0 /\ exponent <> 2047` by decide_tac
  \\ `significand MOD 2 ** 52 = significand - 2 ** 52` by (
    irule arithmeticTheory.MOD_UNIQUE
    \\ qexists_tac `1`
    \\ fs [EVAL ``(2 : num) ** 52``, EVAL ``(2 : num) ** 53``]
    \\ decide_tac)
  \\ `(n2w exponent : word11) <> 0w /\
       (n2w exponent : word11) <> -1w` by
    simp [wordsTheory.n2w_11, EVAL ``(-1w : word11)``]
  \\ simp [binary_ieeeTheory.float_value_def, binary_ieeeTheory.float_to_real_def,
           wordsTheory.dimword_def, wordsTheory.INT_MAX_def, wordsTheory.INT_MIN_def,
           wordsTheory.w2n_n2w]
  \\ full_simp_tac std_ss
       [EVAL ``(2 : num) ** 52``, EVAL ``(2 : num) ** 53``,
        realTheory.REAL_OF_NUM_SUB]
  \\ CONV_TAC RealField.REAL_RAT_REDUCE_CONV
  \\ RealField.REAL_ARITH_TAC
QED

Triviality subnormal_float_value_positive:
  !significand.
    significand < 2 ** 52 ==>
    float_value
      (<|Sign := 0w; Exponent := 0w;
         Significand := n2w significand|> : (52, 11) float) =
    Float (&significand / 2 pow 1074)
Proof
  qx_gen_tac `significand`
  \\ strip_tac
  \\ fs [EVAL ``(2 : num) ** 52``]
  \\ simp [binary_ieeeTheory.float_value_def, binary_ieeeTheory.float_to_real_def,
           wordsTheory.dimword_def, wordsTheory.INT_MAX_def, wordsTheory.INT_MIN_def,
           wordsTheory.w2n_n2w]
  \\ CONV_TAC RealField.REAL_RAT_REDUCE_CONV
  \\ RealField.REAL_ARITH_TAC
QED

Triviality subnormal_rounding_value:
  !rounded.
    rounded <= 2 ** 52 ==>
    float_value
      (<|Sign := 0w; Exponent := if rounded = 2 ** 52 then 1w else 0w;
         Significand := n2w rounded|> : (52, 11) float) =
    Float (&rounded / 2 pow 1074)
Proof
  qx_gen_tac `rounded`
  \\ strip_tac
  \\ Cases_on `rounded = 2 ** 52`
  >- (
    qspecl_then [`1`, `(2 : num) ** 52`] mp_tac normal_float_value_positive
    \\ gvs []
    \\ CONV_TAC RealField.REAL_RAT_REDUCE_CONV
    \\ simp [])
  \\ `rounded < 2 ** 52` by decide_tac
  \\ simp [subnormal_float_value_positive]
QED

Triviality subnormal_rounding_value_signed:
  ∀negative rounded.
    rounded <= 2 ** 52 ⇒
    float_value
      (<|Sign := if negative then 1w else 0w;
         Exponent := if rounded = 2 ** 52 then 1w else 0w;
         Significand := n2w rounded|> : (52, 11) float) =
    Float (if negative then -(&rounded / 2 pow 1074)
           else &rounded / 2 pow 1074)
Proof
  qx_genl_tac [`negative`, `rounded`] >> strip_tac >>
  qspec_then `rounded` mp_tac subnormal_rounding_value >>
  impl_tac >- simp[] >> strip_tac >>
  Cases_on `negative`
  >- (
    qspecl_then
      [`-(&rounded / 2 pow 1074)`,
       `(<|Sign := 0w;
            Exponent := if rounded = 2 ** 52 then 1w else 0w;
            Significand := n2w rounded|> : (52, 11) float)`]
      mp_tac (GEN_ALL binary_ieeeTheory.float_negate) >>
    gvs[binary_ieeeTheory.float_negate_def, EVAL ``(-1w : word1)``]) >>
  gvs[]
QED

Triviality subnormal_candidate:
  ∀negative rounded.
    0 < rounded ∧ rounded <= 2 ** 52 ⇒
    float_is_finite ((<|Sign := if negative then 1w else 0w; Exponent := if rounded = 2 ** 52 then 1w else 0w; Significand := n2w rounded|> : (52, 11) float)) ∧ ¬float_is_zero ((<|Sign := if negative then 1w else 0w; Exponent := if rounded = 2 ** 52 then 1w else 0w; Significand := n2w rounded|> : (52, 11) float)) ∧
    float_to_real ((<|Sign := if negative then 1w else 0w; Exponent := if rounded = 2 ** 52 then 1w else 0w; Significand := n2w rounded|> : (52, 11) float)) =
      (if negative then -(&rounded * (1 / 2 pow 1074))
       else &rounded * (1 / 2 pow 1074)) ∧
    ULP (((<|Sign := if negative then 1w else 0w; Exponent := if rounded = 2 ** 52 then 1w else 0w; Significand := n2w rounded|> : (52, 11) float)).Exponent, (:52)) = 1 / 2 pow 1074 ∧
    ¬(((<|Sign := if negative then 1w else 0w; Exponent := if rounded = 2 ** 52 then 1w else 0w; Significand := n2w rounded|> : (52, 11) float)).Significand = 0w ∧ ((<|Sign := if negative then 1w else 0w; Exponent := if rounded = 2 ** 52 then 1w else 0w; Significand := n2w rounded|> : (52, 11) float)).Exponent <> 1w)
Proof
  qx_genl_tac [`negative`, `rounded`] >> strip_tac >>
  simp_tac std_ss [LET_THM] >>
  qmatch_goalsub_abbrev_tac `float_is_finite candidate` >>
  `float_value candidate =
    Float (if negative then -(&rounded * (1 / 2 pow 1074))
           else &rounded * (1 / 2 pow 1074))` by (
    qspecl_then [`negative`, `rounded`] mp_tac subnormal_rounding_value_signed >>
    simp[Abbr `candidate`, realTheory.real_div]) >>
  `float_is_finite candidate` by
    simp[binary_ieeeTheory.float_is_finite_def] >>
  `float_to_real candidate =
    (if negative then -(&rounded * (1 / 2 pow 1074))
     else &rounded * (1 / 2 pow 1074))` by (
    qspec_then `candidate` mp_tac
      (GEN_ALL binary_ieeeTheory.float_is_finite_float_value) >>
    simp[EQ_SYM_EQ]) >>
  `0 < (&rounded : real) * (1 / 2 pow 1074)` by (
    irule realTheory.REAL_LT_MUL >>
    simp[realTheory.real_div, realTheory.REAL_LT_INV_EQ,
         realTheory.REAL_POW_LT]) >>
  `¬float_is_zero candidate` by (
    simp[binary_ieeeTheory.float_is_zero_def] >>
    Cases_on `negative` >> simp[] >>
    RealField.REAL_ASM_ARITH_TAC) >>
  `ULP (candidate.Exponent, (:52)) = 1 / 2 pow 1074` by (
    Cases_on `rounded = 2 ** 52` >>
    fs[Abbr `candidate`, binary_ieeeTheory.ULP_def,
       wordsTheory.INT_MAX_def, wordsTheory.INT_MIN_def,
       wordsTheory.dimword_def] >>
    CONV_TAC RealField.REAL_RAT_REDUCE_CONV) >>
  `¬(candidate.Significand = 0w ∧ candidate.Exponent <> 1w)` by (
    Cases_on `rounded = 2 ** 52`
    >- fs[Abbr `candidate`, EVAL ``(2 : num) ** 52``] >>
    `rounded < 2 ** 52` by decide_tac >>
    fs[Abbr `candidate`, EVAL ``(2 : num) ** 52``,
       wordsTheory.n2w_11, arithmeticTheory.LESS_MOD]) >>
  fs[]
QED

Triviality fp64_pow2_add:
  !left right. fp64_pow2 (left + right) = fp64_pow2 left * fp64_pow2 right
Proof
  qx_genl_tac [`left`, `right`]
  \\ qspec_then `right` strip_assume_tac integerTheory.INT_NUM_CASES
  \\ gvs [fp64_pow2_add_nat, fp64_pow2_of_num, fp64_pow2_neg_of_num]
  \\ rename1 `fp64_pow2 (left + -&distance)`
  \\ `0 < (2 : real) pow distance` by simp [realTheory.REAL_POW_LT]
  \\ rewrite_tac [GSYM realTheory.real_div]
  \\ asm_simp_tac std_ss [realTheory.REAL_EQ_RDIV_EQ]
  \\ `left + -&distance + &distance = left` by intLib.ARITH_TAC
  \\ qspecl_then [`distance`, `left + -&distance`] mp_tac fp64_pow2_add_nat
  \\ asm_simp_tac std_ss []
QED

Triviality fp64_subnormal_scale:
  !exponent mantissa.
    (mantissa / fp64_pow2 (-1022 - exponent) * 2 pow 52) * (1 / 2 pow 1074) =
    mantissa * fp64_pow2 exponent
Proof
  qx_genl_tac [`exponent`, `mantissa`]
  \\ `exponent + (-1022 - exponent) = (-1022 : int)` by intLib.ARITH_TAC
  \\ `fp64_pow2 (-1022 - exponent) <> 0` by
    metis_tac [fp64_pow2_positive, realTheory.REAL_LT_IMP_NE]
  \\ qspecl_then [`exponent`, `-1022 - exponent`] mp_tac fp64_pow2_add
  \\ asm_simp_tac std_ss []
  \\ rewrite_tac [fp64_pow2_neg_of_num]
  \\ qabbrev_tac `power = fp64_pow2 exponent`
  \\ qabbrev_tac `divisor = fp64_pow2 (-1022 - exponent)`
  \\ `(2r pow 52) * (1 / 2 pow 1074) = inv (2 pow 1022)` by
       (simp_tac std_ss [realTheory.real_div, realTheory.REAL_MUL_LID] >>
        `(1074:num) = 52 + 1022` by decide_tac >>
        pop_assum (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
        simp_tac std_ss [realTheory.POW_ADD, realTheory.REAL_INV_MUL'] >>
        PURE_ONCE_REWRITE_TAC [realTheory.REAL_MUL_ASSOC] >>
        `(2r pow 52) ≠ 0` by simp[realTheory.POW_NZ] >>
        asm_simp_tac std_ss [realTheory.REAL_MUL_RINV, realTheory.REAL_MUL_LID])
  \\ PURE_ONCE_REWRITE_TAC [GSYM realTheory.REAL_MUL_ASSOC]
  \\ pop_assum (fn th => PURE_REWRITE_TAC [th])
  \\ qabbrev_tac `scale = inv (2r pow 1022)`
  \\ rpt (qpat_x_assum `Abbrev _` kall_tac)
  \\ disch_then SUBST1_TAC
  \\ simp_tac std_ss [realTheory.real_div]
  \\ `mantissa * inv divisor * (power * divisor) =
       (divisor * inv divisor) * (mantissa * power)` by
       simp_tac bool_ss [AC realTheory.REAL_MUL_ASSOC realTheory.REAL_MUL_COMM]
  \\ asm_simp_tac std_ss [realTheory.REAL_MUL_RINV, realTheory.REAL_MUL_LID]
QED

Triviality ULP_binary64:
  !exponent.
    exponent < 2048 ==>
    ULP ((n2w exponent : word11), (:52)) =
    2 pow (if exponent = 0 then 1 else exponent) / 2 pow 1075
Proof
  qx_gen_tac `exponent`
  \\ strip_tac
  \\ simp [binary_ieeeTheory.ULP_def, wordsTheory.INT_MAX_def,
           wordsTheory.INT_MIN_def, wordsTheory.dimword_def, wordsTheory.n2w_11,
           wordsTheory.w2n_n2w]
QED

Triviality normal_significand_mod:
  !significand.
    2 ** 52 <= significand /\ significand < 2 ** 53 ==>
    significand MOD 2 ** 52 = significand - 2 ** 52
Proof
  qx_gen_tac `significand`
  \\ strip_tac
  \\ irule arithmeticTheory.MOD_UNIQUE
  \\ qexists_tac `1`
  \\ fs [EVAL ``(2 : num) ** 52``, EVAL ``(2 : num) ** 53``]
  \\ decide_tac
QED

Triviality normal_carry_value_positive:
  !exponent.
    0 < exponent /\ exponent < 2046 ==>
    float_value
      (<|Sign := 0w; Exponent := n2w (exponent + 1);
         Significand := 0w|> : (52, 11) float) =
    Float (&((2 : num) ** 53) * (2 pow exponent / 2 pow 1075))
Proof
  qx_gen_tac `exponent`
  \\ strip_tac
  \\ `0 < exponent + 1 /\ exponent + 1 < 2047` by decide_tac
  \\ `(n2w ((2 : num) ** 52) : 52 word) = 0w` by
    simp [wordsTheory.n2w_11, wordsTheory.dimword_def]
  \\ qspecl_then [`exponent + 1`, `(2 : num) ** 52`]
       mp_tac normal_float_value_positive
  \\ qpat_assum `(n2w ((2 : num) ** 52) : 52 word) = 0w`
       SUBST1_TAC
  \\ asm_simp_tac (srw_ss())
       [EVAL ``(2 : num) ** 52``, EVAL ``(2 : num) ** 53``,
        realTheory.REAL_POW_ADD, realTheory.POW_1]
  \\ disch_then SUBST1_TAC
  \\ CONV_TAC RealField.REAL_RAT_REDUCE_CONV
  \\ RealField.REAL_ARITH_TAC
QED

Triviality normal_carry_ULP:
  !exponent.
    exponent < 2046 ==>
    ULP ((n2w (exponent + 1) : word11), (:52)) =
      2 * (2 pow exponent / 2 pow 1075)
Proof
  qx_gen_tac `exponent`
  \\ strip_tac
  \\ `exponent + 1 < 2048 /\ exponent + 1 <> 0` by decide_tac
  \\ simp [ULP_binary64, realTheory.REAL_POW_ADD, realTheory.POW_1]
  \\ RealField.REAL_ARITH_TAC
QED

Triviality normal_rounding_value_signed:
  ∀negative exponent rounded.
    0 < exponent ∧ exponent < 2047 ∧
    2 ** 52 <= rounded ∧ rounded <= 2 ** 53 ∧
    (rounded = 2 ** 53 ⇒ exponent < 2046) ⇒
    float_value
      (<|Sign := if negative then 1w else 0w;
         Exponent := if rounded = 2 ** 53 then n2w (exponent + 1)
                     else n2w exponent;
         Significand := if rounded = 2 ** 53 then 0w else n2w rounded|>
       : (52, 11) float) =
    Float (if negative then -(&rounded * (2 pow exponent / 2 pow 1075))
           else &rounded * (2 pow exponent / 2 pow 1075))
Proof
  qx_genl_tac [`negative`, `exponent`, `rounded`] >> strip_tac >>
  `float_value
     (<|Sign := 0w;
        Exponent := if rounded = 2 ** 53 then n2w (exponent + 1)
                    else n2w exponent;
        Significand := if rounded = 2 ** 53 then 0w else n2w rounded|>
      : (52, 11) float) =
   Float (&rounded * (2 pow exponent / 2 pow 1075))` by (
    Cases_on `rounded = 2 ** 53`
    >- (
      qspec_then `exponent` mp_tac normal_carry_value_positive >> gvs[]) >>
    `rounded < 2 ** 53` by decide_tac >>
    qspecl_then [`exponent`, `rounded`] mp_tac normal_float_value_positive >>
    impl_tac >- decide_tac >> simp[]) >>
  Cases_on `negative`
  >- (
    qspecl_then
      [`-(&rounded * (2 pow exponent / 2 pow 1075))`,
       `(<|Sign := 0w;
            Exponent := if rounded = 2 ** 53 then n2w (exponent + 1)
                        else n2w exponent;
            Significand := if rounded = 2 ** 53 then 0w else n2w rounded|>
         : (52, 11) float)`]
      mp_tac (GEN_ALL binary_ieeeTheory.float_negate) >>
    gvs[binary_ieeeTheory.float_negate_def, EVAL ``(-1w : word1)``]) >>
  gvs[]
QED

Triviality normal_candidate:
  ∀negative exponent rounded.
    0 < exponent ∧ exponent < 2047 ∧
    2 ** 52 <= rounded ∧ rounded <= 2 ** 53 ∧
    (rounded = 2 ** 53 ⇒ exponent < 2046) ⇒
    float_is_finite ((<|Sign := if negative then 1w else 0w; Exponent := if rounded = 2 ** 53 then n2w (exponent + 1) else n2w exponent; Significand := if rounded = 2 ** 53 then 0w else n2w rounded|> : (52, 11) float)) ∧ ¬float_is_zero ((<|Sign := if negative then 1w else 0w; Exponent := if rounded = 2 ** 53 then n2w (exponent + 1) else n2w exponent; Significand := if rounded = 2 ** 53 then 0w else n2w rounded|> : (52, 11) float)) ∧
    float_to_real ((<|Sign := if negative then 1w else 0w; Exponent := if rounded = 2 ** 53 then n2w (exponent + 1) else n2w exponent; Significand := if rounded = 2 ** 53 then 0w else n2w rounded|> : (52, 11) float)) =
      (if negative then -(&rounded * (2 pow exponent / 2 pow 1075)) else &rounded * (2 pow exponent / 2 pow 1075)) ∧
    abs (float_to_real ((<|Sign := if negative then 1w else 0w; Exponent := if rounded = 2 ** 53 then n2w (exponent + 1) else n2w exponent; Significand := if rounded = 2 ** 53 then 0w else n2w rounded|> : (52, 11) float))) = &rounded * (2 pow exponent / 2 pow 1075) ∧
    ULP (((<|Sign := if negative then 1w else 0w; Exponent := if rounded = 2 ** 53 then n2w (exponent + 1) else n2w exponent; Significand := if rounded = 2 ** 53 then 0w else n2w rounded|> : (52, 11) float)).Exponent, (:52)) =
      (if rounded = 2 ** 53 then 2 * (2 pow exponent / 2 pow 1075) else (2 pow exponent / 2 pow 1075)) ∧
    (((<|Sign := if negative then 1w else 0w; Exponent := if rounded = 2 ** 53 then n2w (exponent + 1) else n2w exponent; Significand := if rounded = 2 ** 53 then 0w else n2w rounded|> : (52, 11) float)).Significand = 0w ⇒ rounded = 2 ** 52 ∨ rounded = 2 ** 53) ∧
    (word_lsb ((<|Sign := if negative then 1w else 0w; Exponent := if rounded = 2 ** 53 then n2w (exponent + 1) else n2w exponent; Significand := if rounded = 2 ** 53 then 0w else n2w rounded|> : (52, 11) float)).Significand ⇔ ODD rounded) ∧
    abs (float_to_real ((<|Sign := if negative then 1w else 0w; Exponent := if rounded = 2 ** 53 then n2w (exponent + 1) else n2w exponent; Significand := if rounded = 2 ** 53 then 0w else n2w rounded|> : (52, 11) float))) <= largest (:52 # 11) ∧
    ulp (:52 # 11) <= (2 pow exponent / 2 pow 1075)
Proof
  qx_genl_tac [`negative`, `exponent`, `rounded`] >> strip_tac >>
  simp_tac std_ss [LET_THM] >>
  qabbrev_tac `scale = 2 pow exponent / 2 pow 1075` >>
  qmatch_goalsub_abbrev_tac `float_is_finite (candidate : (52, 11) float)` >>
  `0 < scale` by (
    simp[Abbr `scale`, realTheory.REAL_LT_DIV, realTheory.REAL_POW_LT]) >>
  `0 < rounded` by (fs[EVAL ``(2 : num) ** 52``] >> decide_tac) >>
  `0 < (&rounded : real) * scale` by (
    irule realTheory.REAL_LT_MUL >> simp[]) >>
  `float_value candidate =
    Float (if negative then -(&rounded * scale) else &rounded * scale)` by (
    qspecl_then [`negative`, `exponent`, `rounded`] mp_tac
      normal_rounding_value_signed >>
    simp[Abbr `candidate`, Abbr `scale`]) >>
  `float_is_finite candidate` by
    simp[binary_ieeeTheory.float_is_finite_def] >>
  `float_to_real candidate =
    (if negative then -(&rounded * scale) else &rounded * scale)` by (
    qspec_then `candidate` mp_tac
      (GEN_ALL binary_ieeeTheory.float_is_finite_float_value) >>
    simp[EQ_SYM_EQ]) >>
  `abs (float_to_real candidate) = &rounded * scale ∧
   ¬float_is_zero candidate` by (
    Cases_on `negative` >>
    simp[binary_ieeeTheory.float_is_zero_def, realTheory.ABS_NEG] >>
    RealField.REAL_ASM_ARITH_TAC) >>
  `ULP (candidate.Exponent, (:52)) =
    (if rounded = 2 ** 53 then 2 * scale else scale)` by (
    Cases_on `rounded = 2 ** 53`
    >- (
      qspec_then `exponent` mp_tac normal_carry_ULP >>
      fs[Abbr `candidate`, Abbr `scale`]) >>
    `exponent < 2048 ∧ exponent <> 0` by decide_tac >>
    fs[Abbr `candidate`, ULP_binary64, Abbr `scale`]) >>
  `(candidate.Significand = 0w ⇒
    rounded = 2 ** 52 ∨ rounded = 2 ** 53)` by (
    Cases_on `rounded = 2 ** 53` >- simp[] >>
    `rounded < 2 ** 53` by decide_tac >>
    `rounded MOD 2 ** 52 = rounded - 2 ** 52` by (
      irule normal_significand_mod >> simp[]) >>
    fs[Abbr `candidate`, wordsTheory.n2w_11, wordsTheory.dimword_def,
       EVAL ``(2 : num) ** 52``, EVAL ``(2 : num) ** 53``] >> decide_tac) >>
  `(word_lsb candidate.Significand ⇔ ODD rounded)` by (
    Cases_on `rounded = 2 ** 53` >>
    fs[Abbr `candidate`, wordsTheory.word_lsb_n2w,
       EVAL ``(2 : num) ** 53``]) >>
  `abs (float_to_real candidate) <= largest (:52 # 11)` by (
    qspec_then `candidate` mp_tac (GEN_ALL binary_ieeeTheory.abs_float_bounds) >>
    simp[]) >>
  `ulp (:52 # 11) <= scale` by (
    `exponent < 2048 ∧ exponent <> 0` by decide_tac >>
    `ULP ((n2w exponent : word11), (:52)) = scale` by
      simp[ULP_binary64, Abbr `scale`] >>
    qpat_x_assum `ULP ((n2w exponent : word11), (:52)) = scale`
      (fn original_ulp => once_rewrite_tac [GSYM original_ulp]) >>
    irule binary_ieeeTheory.ulp_lt_ULP) >>
  fs[EVAL ``(2 : num) ** 52``, EVAL ``(2 : num) ** 53``]
QED

Triviality fp64_normal_scale:
  !exponent mantissa.
    -1022 <= exponent ==>
    (mantissa * 2 pow 52) * (2 pow Num (exponent + 1023) / 2 pow 1075) =
    mantissa * fp64_pow2 exponent
Proof
  qx_genl_tac [`exponent`, `mantissa`]
  \\ strip_tac
  \\ `0 <= exponent + 1023` by intLib.ARITH_TAC
  \\ `(&Num (exponent + 1023) : int) = exponent + 1023` by simp []
  \\ `fp64_pow2 (exponent + 1023) = 2 pow Num (exponent + 1023)` by (
    qspec_then `Num (exponent + 1023)` mp_tac fp64_pow2_of_num
    \\ asm_simp_tac std_ss [])
  \\ qspecl_then [`exponent`, `1023 : int`] mp_tac fp64_pow2_add
  \\ asm_simp_tac std_ss [fp64_pow2_of_num]
  \\ disch_then kall_tac
  \\ CONV_TAC RealField.REAL_RAT_REDUCE_CONV
  \\ RealField.REAL_ARITH_TAC
QED

Triviality normal_scale_below_largest:
  !exponent value.
    0 < exponent /\ exponent < 2046 /\
    0 <= value /\ value < &((2 : num) ** 53) ==>
    value * (2 pow exponent / 2 pow 1075) < largest (:52 # 11)
Proof
  qx_genl_tac [`exponent`, `value`]
  \\ strip_tac
  \\ qabbrev_tac `scale = 2 pow exponent / ((2 : real) pow 1075)`
  \\ `exponent <= 2045` by decide_tac
  \\ `2 pow exponent <= (2 : real) pow 2045` by (
    irule realTheory.REAL_POW_MONO
    \\ simp [])
  \\ `0 < scale` by
    simp [Abbr `scale`, realTheory.REAL_LT_DIV, realTheory.REAL_POW_LT]
  \\ `scale <= (2 : real) pow 970` by (
    qpat_assum `2 pow exponent <= (2 : real) pow 2045` mp_tac
    \\ simp_tac std_ss [Abbr `scale`]
    \\ CONV_TAC RealField.REAL_RAT_REDUCE_CONV
    \\ RealField.REAL_ARITH_TAC)
  \\ `value * scale < &((2 : num) ** 53) * scale` by (
    irule realTheory.REAL_LT_RMUL_IMP
    \\ asm_simp_tac std_ss [])
  \\ `&((2 : num) ** 53) * scale <= (2 : real) pow 1023` by (
    qpat_assum `scale <= (2 : real) pow 970` mp_tac
    \\ CONV_TAC RealField.REAL_RAT_REDUCE_CONV
    \\ RealField.REAL_ARITH_TAC)
  \\ qspecl_then [`value * scale`, `(2 : real) pow 1023`, `largest (:52 # 11)`]
       match_mp_tac realTheory.REAL_LT_TRANS
  \\ conj_tac
  >- RealField.REAL_ASM_ARITH_TAC
  \\ simp [binary_ieeeTheory.largest_def, wordsTheory.INT_MAX_def,
           wordsTheory.INT_MIN_def, wordsTheory.UINT_MAX_def, wordsTheory.dimword_def]
  \\ CONV_TAC RealField.REAL_RAT_REDUCE_CONV
QED

Triviality round_increment_not_lower:
  !lower increment bound.
    bound <= lower ==>
    ~(increment /\ (if increment then SUC lower else lower) = bound)
Proof
  qx_genl_tac [`lower`, `increment`, `bound`]
  \\ strip_tac
  \\ Cases_on `increment`
  \\ simp []
  \\ decide_tac
QED

Triviality round_increment_reaches_upper:
  !lower increment bound.
    lower < bound ==>
    (increment /\ (if increment then SUC lower else lower) = bound <=>
     (if increment then SUC lower else lower) = bound)
Proof
  qx_genl_tac [`lower`, `increment`, `bound`]
  \\ strip_tac
  \\ Cases_on `increment`
  \\ simp []
  \\ decide_tac
QED

Triviality fp64_normal_bias:
  !exponent.
    -1022 <= exponent ==>
    0 < Num (exponent + 1023) /\
    (&Num (exponent + 1023) : int) = exponent + 1023 /\
    Num (exponent + 1023 + 1) = Num (exponent + 1023) + 1 /\
    (if exponent + 1023 < 0 then 0 else exponent + 1023) = exponent + 1023
Proof
  qx_gen_tac `exponent`
  \\ strip_tac
  \\ `0 < exponent + 1023 /\ ~(exponent + 1023 < 0)` by intLib.ARITH_TAC
  \\ `0 <= exponent + 1023` by intLib.ARITH_TAC
  \\ `(&Num (exponent + 1023) : int) = exponent + 1023` by simp []
  \\ `0 < Num (exponent + 1023)` by (
    rewrite_tac [GSYM integerTheory.INT_LT]
    \\ asm_simp_tac std_ss [])
  \\ qspecl_then [`Num (exponent + 1023)`, `1`] mp_tac integerTheory.NUM_INT_ADD
  \\ asm_simp_tac std_ss []
QED

Triviality floor_nat_interval:
  !(scaled : real) (lower_bound : num) upper_bound.
    &lower_bound <= scaled /\ scaled < &upper_bound ==>
    lower_bound <= (Num (flr scaled)) /\ (Num (flr scaled)) < upper_bound /\
    0 <= scaled - &(Num (flr scaled)) /\ scaled - &(Num (flr scaled)) < 1
Proof
  qx_genl_tac [`scaled`, `lower_bound`, `upper_bound`] \\ strip_tac
  \\ `0 <= scaled` by (
    `0 <= (&lower_bound : real)` by simp []
    \\ RealField.REAL_ASM_ARITH_TAC)
  \\ drule nonnegative_floor_nat \\ strip_tac
  \\ qspec_then `scaled` mp_tac intrealTheory.INT_FLOOR_BOUNDS
  \\ qpat_assum `(&Num (flr scaled) : real) = _`
       (fn cast => rewrite_tac
         [intrealTheory.real_of_int_add, intrealTheory.real_of_int_num,
          GSYM cast])
  \\ strip_tac
  \\ simp_tac std_ss [LET_THM]
  \\ qabbrev_tac `lower = Num (flr scaled)`
  \\ `lower < upper_bound` by (
    rewrite_tac [GSYM realTheory.REAL_LT]
    \\ RealField.REAL_ASM_ARITH_TAC)
  \\ `lower_bound <= lower` by (
    CCONTR_TAC
    \\ `(&lower : real) + 1 <= &lower_bound` by (
      simp_tac std_ss [realTheory.REAL_OF_NUM_SUC, realTheory.REAL_LE]
      \\ decide_tac)
    \\ RealField.REAL_ASM_ARITH_TAC)
  \\ simp []
  \\ RealField.REAL_ASM_ARITH_TAC
QED

Triviality fp64_normal_scaled_floor:
  !mantissa.
    1 <= mantissa /\ mantissa < 2 ==>
    2 ** 52 <= (Num (flr (mantissa * 2 pow 52))) /\ (Num (flr (mantissa * 2 pow 52))) < 2 ** 53 /\ 0 <= (mantissa * 2 pow 52 - &(Num (flr (mantissa * 2 pow 52)))) /\ (mantissa * 2 pow 52 - &(Num (flr (mantissa * 2 pow 52)))) < 1
Proof
  qx_gen_tac `mantissa` \\ strip_tac
  \\ qspecl_then [`mantissa * 2 pow 52`, `(2 : num) ** 52`, `(2 : num) ** 53`]
       mp_tac floor_nat_interval
  \\ impl_tac
  >- (
    CONV_TAC RealField.REAL_RAT_REDUCE_CONV
    \\ RealField.REAL_ASM_ARITH_TAC)
  \\ simp_tac std_ss [LET_THM]
QED

Triviality fp64_subnormal_scaled_floor:
  !exponent mantissa.
    exponent < -1022 /\ 1 <= mantissa /\ mantissa < 2 ==>
    0 < (mantissa / fp64_pow2 (-1022 - exponent) * 2 pow 52) /\ (mantissa / fp64_pow2 (-1022 - exponent) * 2 pow 52) < &((2 : num) ** 52) /\ (Num (flr (mantissa / fp64_pow2 (-1022 - exponent) * 2 pow 52))) < 2 ** 52 /\
    0 <= ((mantissa / fp64_pow2 (-1022 - exponent) * 2 pow 52) - &(Num (flr (mantissa / fp64_pow2 (-1022 - exponent) * 2 pow 52)))) /\ ((mantissa / fp64_pow2 (-1022 - exponent) * 2 pow 52) - &(Num (flr (mantissa / fp64_pow2 (-1022 - exponent) * 2 pow 52)))) < 1
Proof
  qx_genl_tac [`exponent`, `mantissa`] \\ strip_tac
  \\ `2 <= fp64_pow2 (-1022 - exponent)` by (
    qspecl_then [`1`, `-1022 - exponent`] mp_tac fp64_pow2_monotone
    \\ impl_tac >- intLib.ARITH_TAC
    \\ simp_tac std_ss [EVAL ``fp64_pow2 1``])
  \\ `0 < fp64_pow2 (-1022 - exponent)` by simp [fp64_pow2_positive]
  \\ `0 < mantissa` by RealField.REAL_ASM_ARITH_TAC
  \\ `0 < mantissa / fp64_pow2 (-1022 - exponent)` by
    simp [realTheory.REAL_LT_DIV]
  \\ `mantissa / fp64_pow2 (-1022 - exponent) < 1` by (
    asm_simp_tac std_ss [realTheory.REAL_LT_LDIV_EQ, realTheory.REAL_MUL_LID]
    \\ RealField.REAL_ASM_ARITH_TAC)
  \\ simp_tac std_ss [LET_THM]
  \\ qmatch_goalsub_abbrev_tac `Num (flr scaled)`
  \\ `0 < scaled /\ scaled < &((2 : num) ** 52)` by (
    simp_tac std_ss [Abbr `scaled`]
    \\ qpat_assum `mantissa / _ < 1` mp_tac
    \\ qpat_assum `0 < mantissa / _` mp_tac
    \\ rpt (pop_assum kall_tac)
    \\ CONV_TAC RealField.REAL_RAT_REDUCE_CONV
    \\ qabbrev_tac `ratio = mantissa / fp64_pow2 (-1022 - exponent)`
    \\ RealField.REAL_ARITH_TAC)
  \\ qspecl_then [`scaled`, `0`, `(2 : num) ** 52`] mp_tac floor_nat_interval
  \\ gvs [LET_THM, realTheory.REAL_LE_LT, EVAL ``(2 : num) ** 52``]
QED

Triviality normalized_fp64_source:
  !negative exponent mantissa.
    1 <= mantissa /\ mantissa < 2 ==>
    0 < (mantissa * fp64_pow2 exponent) /\ abs (if negative then -(mantissa * fp64_pow2 exponent) else (mantissa * fp64_pow2 exponent)) = (mantissa * fp64_pow2 exponent) /\
    (abs (if negative then -(mantissa * fp64_pow2 exponent) else (mantissa * fp64_pow2 exponent)) < 2 / 2 pow (INT_MAX (:11)) <=> exponent < -1022) /\
    (2 pow (INT_MIN (:11)) <= abs (if negative then -(mantissa * fp64_pow2 exponent) else (mantissa * fp64_pow2 exponent)) <=> 1024 <= exponent)
Proof
  qx_genl_tac [`negative`, `exponent`, `mantissa`] \\ strip_tac
  \\ `0 < mantissa` by RealField.REAL_ASM_ARITH_TAC
  \\ `0 < mantissa * fp64_pow2 exponent` by
    (irule realTheory.REAL_LT_MUL \\ simp [fp64_pow2_positive])
  \\ `0 <= mantissa * fp64_pow2 exponent` by
    (irule realTheory.REAL_LT_IMP_LE \\ simp [])
  \\ `2 / 2 pow (INT_MAX (:11)) = fp64_pow2 (-1022)` by (
    simp [fp64_pow2_def, wordsTheory.INT_MAX_def,
          wordsTheory.INT_MIN_def, wordsTheory.dimword_def]
    \\ CONV_TAC RealField.REAL_RAT_REDUCE_CONV)
  \\ `2 pow (INT_MIN (:11)) = fp64_pow2 1024` by (
    simp [fp64_pow2_def, wordsTheory.INT_MIN_def])
  \\ qspecl_then [`exponent`, `mantissa`, `-1022`]
       mp_tac normalized_pow2_threshold
  \\ impl_tac >- simp []
  \\ strip_tac
  \\ qspecl_then [`exponent`, `mantissa`, `1024`]
       mp_tac normalized_pow2_threshold
  \\ impl_tac >- simp []
  \\ strip_tac
  \\ `abs (mantissa * fp64_pow2 exponent) = mantissa * fp64_pow2 exponent` by
    asm_simp_tac std_ss [realTheory.ABS_REFL]
  \\ Cases_on `negative`
  \\ asm_simp_tac std_ss
       [LET_THM, realTheory.ABS_NEG, GSYM realTheory.REAL_NOT_LT,
        GSYM integerTheory.INT_NOT_LT]
QED

Definition nearest_even_nat_def:
  nearest_even_nat (lower : num) (error : real) =
    if 1 / 2 < error \/ error = 1 / 2 /\ ODD lower then SUC lower else lower
End

Triviality nearest_even_nat_bounds:
  !lower error.
    lower <= nearest_even_nat lower error /\
    nearest_even_nat lower error <= SUC lower
Proof
  qx_genl_tac [`lower`, `error`]
  \\ Cases_on `1 / 2 < error \/ error = 1 / 2 /\ ODD lower`
  \\ simp [nearest_even_nat_def]
QED

Triviality nearest_even_nat_error:
  !lower error.
    0 <= error /\ error < 1 ==>
    abs (&(nearest_even_nat lower error) - (&lower + error)) <= 1 / 2 /\
    (abs (&(nearest_even_nat lower error) - (&lower + error)) = 1 / 2 ==>
     ~ODD (nearest_even_nat lower error))
Proof
  qx_genl_tac [`lower`, `error`]
  \\ strip_tac
  \\ `abs (&(nearest_even_nat lower error) - (&lower + error)) <= 1 / 2 /\
       (abs (&(nearest_even_nat lower error) - (&lower + error)) = 1 / 2 ==>
        error = 1 / 2)` by (
    qspecl_then [`&lower`, `error`, `ODD lower`] mp_tac nearest_even_error_bound
    \\ Cases_on `1 / 2 < error \/ error = 1 / 2 /\ ODD lower`
    \\ asm_simp_tac std_ss
         [nearest_even_nat_def, LET_THM, intrealTheory.real_of_int_add,
          intrealTheory.real_of_int_num, realTheory.REAL_OF_NUM_SUC])
  \\ conj_tac >- simp []
  \\ strip_tac
  \\ gvs []
  \\ Cases_on `ODD lower`
  \\ simp [nearest_even_nat_def, arithmeticTheory.ODD]
QED

Triviality nearest_even_nat_positive:
  !lower error.
    0 <= error /\ error < 1 ==>
    (0 < nearest_even_nat lower error <=> 1 / 2 < &lower + error)
Proof
  qx_genl_tac [`lower`, `error`]
  \\ strip_tac
  \\ namedCases_on `lower` ["", "previous"]
  >- simp [nearest_even_nat_def, arithmeticTheory.ODD, COND_RAND]
  \\ `0 < nearest_even_nat (SUC previous) error` by (
    qspecl_then [`SUC previous`, `error`] mp_tac nearest_even_nat_bounds
    \\ decide_tac)
  \\ simp []
  \\ `0 <= (&previous : real)` by simp []
  \\ simp_tac std_ss [GSYM realTheory.REAL_OF_NUM_SUC]
  \\ RealField.REAL_ASM_ARITH_TAC
QED

Triviality nearest_even_nat_scaled_error:
  !lower error scale.
    0 <= error /\ error < 1 /\ 0 < scale ==>
    2 * abs (&(nearest_even_nat lower error) * scale -
             (&lower + error) * scale) <= scale /\
    (2 * abs (&(nearest_even_nat lower error) * scale -
              (&lower + error) * scale) = scale ==>
     ~ODD (nearest_even_nat lower error))
Proof
  qx_genl_tac [`lower`, `error`, `scale`]
  \\ strip_tac
  \\ qspecl_then [`lower`, `error`] mp_tac nearest_even_nat_error
  \\ impl_tac >- simp []
  \\ disch_then strip_assume_tac
  \\ `0 <= scale /\ scale <> 0` by (
    qpat_assum `0 < scale` mp_tac
    \\ RealField.REAL_ARITH_TAC)
  \\ rewrite_tac [GSYM realTheory.REAL_SUB_RDISTRIB, realTheory.ABS_MUL]
  \\ asm_simp_tac std_ss [realTheory.ABS_REFL, realTheory.REAL_MUL_ASSOC]
  \\ qabbrev_tac `distance = abs (&(nearest_even_nat lower error) - (&lower + error))`
  \\ `abs scale = scale` by simp [realTheory.ABS_REFL]
  \\ asm_simp_tac std_ss []
  \\ `2 * distance <= 1` by (
    qpat_assum `distance <= 1 / 2` mp_tac
    \\ RealField.REAL_ARITH_TAC)
  \\ conj_tac
  >- (
    qspecl_then [`scale`, `2 * distance`, `1`] mp_tac realTheory.REAL_LE_RMUL_IMP
    \\ asm_simp_tac std_ss [realTheory.REAL_MUL_LID])
  \\ strip_tac
  \\ `2 * distance = 1` by (
    qspecl_then [`2 * distance`, `1`, `scale`] mp_tac realTheory.REAL_EQ_RMUL_IMP
    \\ asm_simp_tac std_ss [realTheory.REAL_MUL_LID])
  \\ `distance = 1 / 2` by (
    qpat_assum `2 * distance = 1` mp_tac
    \\ RealField.REAL_ARITH_TAC)
  \\ fs []
QED

Triviality round_nearest_even_scaled:
  !lower error scale (candidate : (52, 11) float).
    0 <= error /\ error < 1 /\ 0 < scale /\
    float_value candidate = Float (&(nearest_even_nat lower error) * scale) /\
    (candidate.Significand = 0w /\ candidate.Exponent <> 1w ==>
      &(nearest_even_nat lower error) <= &lower + error) /\
    ULP (candidate.Exponent, (:52)) = scale /\
    (word_lsb candidate.Significand <=> ODD (nearest_even_nat lower error)) /\
    ulp (:52 # 11) < 2 * ((&lower + error) * scale) /\
    (&lower + error) * scale < threshold (:52 # 11) ==>
    round roundTiesToEven ((&lower + error) * scale) = candidate
Proof
  qx_genl_tac [`lower`, `error`, `scale`, `candidate`]
  \\ strip_tac
  \\ `0 <= scale` by (irule realTheory.REAL_LT_IMP_LE \\ simp [])
  \\ `abs (&(nearest_even_nat lower error) * scale) =
         &(nearest_even_nat lower error) * scale /\
       abs ((&lower + error) * scale) = (&lower + error) * scale` by (
    simp_tac std_ss [realTheory.ABS_REFL]
    \\ conj_tac
    >- (irule realTheory.REAL_LE_MUL \\ simp [])
    \\ irule realTheory.REAL_LE_MUL
    \\ conj_tac >- (irule realTheory.REAL_LE_ADD \\ simp [])
    \\ simp [])
  \\ qspecl_then [`lower`, `error`, `scale`] mp_tac nearest_even_nat_scaled_error
  \\ impl_tac >- simp []
  \\ disch_then strip_assume_tac
  \\ `candidate.Significand = 0w /\ candidate.Exponent <> 1w ==>
       &(nearest_even_nat lower error) * scale <= (&lower + error) * scale` by (
    strip_tac
    \\ `&(nearest_even_nat lower error) <= &lower + error` by fs []
    \\ qspecl_then [`scale`, `&(nearest_even_nat lower error)`, `&lower + error`]
         mp_tac realTheory.REAL_LE_RMUL_IMP
    \\ asm_simp_tac std_ss [])
  \\ qspecl_then [`candidate`, `(&lower + error) * scale`,
                    `&(nearest_even_nat lower error) * scale`]
       match_mp_tac binary_ieeeTheory.round_roundTiesToEven
  \\ asm_simp_tac std_ss []
QED

Triviality normal_scale_above_ulp:
  !exponent lower error.
    0 < exponent /\ exponent < 2047 /\ 2 ** 52 <= lower /\ 0 <= error ==>
    ulp (:52 # 11) < 2 * ((&lower + error) * (2 pow exponent / 2 pow 1075))
Proof
  qx_genl_tac [`exponent`, `lower`, `error`]
  \\ strip_tac
  \\ `0 < 2 pow exponent / ((2 : real) pow 1075)` by
    simp [realTheory.REAL_LT_DIV, realTheory.REAL_POW_LT]
  \\ `ULP ((n2w exponent : word11), (:52)) = 2 pow exponent / 2 pow 1075` by (
    `exponent < 2048 /\ exponent <> 0` by decide_tac
    \\ simp [ULP_binary64])
  \\ irule realTheory.REAL_LET_TRANS
  \\ qexists_tac `2 pow exponent / ((2 : real) pow 1075)`
  \\ conj_tac
  >- (
    `1 < lower` by (
      qpat_assum `2 ** 52 <= lower` mp_tac
      \\ simp_tac std_ss [EVAL ``(2 : num) ** 52``]
      \\ decide_tac)
    \\ `1 < (&lower : real)` by simp []
    \\ `1 < 2 * (&lower + error)` by RealField.REAL_ASM_ARITH_TAC
    \\ qspecl_then [`1`, `2 * (&lower + error)`,
                      `2 pow exponent / ((2 : real) pow 1075)`]
         mp_tac realTheory.REAL_LT_RMUL_IMP
    \\ asm_simp_tac std_ss [realTheory.REAL_MUL_LID, realTheory.REAL_MUL_ASSOC])
  \\ qpat_assum `ULP ((n2w exponent : word11), (:52)) = _`
       (fn exponent_ulp => rewrite_tac [GSYM exponent_ulp])
  \\ irule binary_ieeeTheory.ulp_lt_ULP
QED

Triviality integer_unit_interval_exact:
  !lower rounded error.
    lower <= rounded /\ rounded <= SUC lower /\ 0 <= error /\ error < 1 ==>
    ((&rounded : real) = &lower + error <=> rounded = lower /\ error = 0)
Proof
  qx_genl_tac [`lower`, `rounded`, `error`]
  \\ strip_tac
  \\ Cases_on `rounded = lower`
  >- (
    asm_simp_tac std_ss []
    \\ RealField.REAL_ARITH_TAC)
  \\ `rounded = SUC lower` by decide_tac
  \\ asm_simp_tac std_ss [GSYM realTheory.REAL_OF_NUM_SUC]
  \\ RealField.REAL_ASM_ARITH_TAC
QED

Triviality round_nearest_even_negative_scaled:
  !lower error scale (candidate : (52, 11) float).
    0 <= error /\ error < 1 /\ 0 < scale /\
    float_value candidate = Float (-(&(nearest_even_nat lower error) * scale)) /\
    (candidate.Significand = 0w /\ candidate.Exponent <> 1w ==>
      &(nearest_even_nat lower error) <= &lower + error) /\
    ULP (candidate.Exponent, (:52)) = scale /\
    (word_lsb candidate.Significand <=> ODD (nearest_even_nat lower error)) /\
    ulp (:52 # 11) < 2 * ((&lower + error) * scale) /\
    (&lower + error) * scale < threshold (:52 # 11) ==>
    round roundTiesToEven (-((&lower + error) * scale)) = candidate
Proof
  qx_genl_tac [`lower`, `error`, `scale`, `candidate`]
  \\ strip_tac
  \\ `0 <= scale` by (irule realTheory.REAL_LT_IMP_LE \\ simp [])
  \\ `abs (&(nearest_even_nat lower error) * scale) =
         &(nearest_even_nat lower error) * scale /\
       abs ((&lower + error) * scale) = (&lower + error) * scale` by (
    simp_tac std_ss [realTheory.ABS_REFL]
    \\ conj_tac
    >- (irule realTheory.REAL_LE_MUL \\ simp [])
    \\ irule realTheory.REAL_LE_MUL
    \\ conj_tac >- (irule realTheory.REAL_LE_ADD \\ simp [])
    \\ simp [])
  \\ qspecl_then [`lower`, `error`, `scale`] mp_tac nearest_even_nat_scaled_error
  \\ impl_tac >- simp []
  \\ disch_then strip_assume_tac
  \\ `candidate.Significand = 0w /\ candidate.Exponent <> 1w ==>
       &(nearest_even_nat lower error) * scale <= (&lower + error) * scale` by (
    strip_tac
    \\ `&(nearest_even_nat lower error) <= &lower + error` by fs []
    \\ qspecl_then [`scale`, `&(nearest_even_nat lower error)`, `&lower + error`]
         mp_tac realTheory.REAL_LE_RMUL_IMP
    \\ asm_simp_tac std_ss [])
  \\ qspecl_then [`candidate`, `-((&lower + error) * scale)`,
                    `-(&(nearest_even_nat lower error) * scale)`]
       match_mp_tac binary_ieeeTheory.round_roundTiesToEven
  \\ asm_simp_tac std_ss [realTheory.ABS_NEG, realTheory.REAL_SUB_NEG2]
  \\ ONCE_REWRITE_TAC [realTheory.ABS_SUB]
  \\ asm_simp_tac std_ss []
QED

Triviality subnormal_float_round_nearest_signed:
  !negative lower error.
    0 <= error /\ error < 1 /\ &lower + error < &((2 : num) ** 52) ==>
    float_round roundTiesToEven negative
      (if negative then -((&lower + error) * (1 / 2 pow 1074)) else ((&lower + error) * (1 / 2 pow 1074))) =
      (<|Sign := if negative then 1w else 0w;
         Exponent := if nearest_even_nat lower error = 2 ** 52 then 1w else 0w;
         Significand := n2w (nearest_even_nat lower error)|> : (52, 11) float)
Proof
  qx_genl_tac [`negative`, `lower`, `error`]
  \\ strip_tac
  \\ simp_tac std_ss [LET_THM]
  \\ qmatch_goalsub_abbrev_tac `(&lower + error) * scale`
  \\ qmatch_goalsub_abbrev_tac
       `float_round _ _ (if negative then -magnitude else magnitude)`
  \\ qabbrev_tac `rounded = nearest_even_nat lower error`
  \\ qmatch_goalsub_abbrev_tac `float_round _ _ _ = candidate`
  \\ `0 < scale` by
    simp [Abbr `scale`, realTheory.real_div, realTheory.REAL_LT_INV_EQ,
          realTheory.REAL_POW_LT]
  \\ `lower < 2 ** 52` by (
    rewrite_tac [GSYM realTheory.REAL_LT]
    \\ RealField.REAL_ASM_ARITH_TAC)
  \\ `rounded <= 2 ** 52` by (
    qspecl_then [`lower`, `error`] mp_tac nearest_even_nat_bounds
    \\ qpat_assum `lower < 2 ** 52` mp_tac
    \\ simp_tac std_ss [Abbr `rounded`]
    \\ rpt (pop_assum kall_tac)
    \\ decide_tac)
  \\ Cases_on `1 / 2 < &lower + error`
  >- (
    `0 < rounded` by fs [Abbr `rounded`, nearest_even_nat_positive]
    \\ `float_is_finite candidate /\ ~float_is_zero candidate /\
         ULP (candidate.Exponent, (:52)) = scale /\
         ~(candidate.Significand = 0w /\ candidate.Exponent <> 1w)` by (
      qspecl_then [`negative`, `rounded`] mp_tac subnormal_candidate
      \\ simp [LET_THM, Abbr `candidate`, Abbr `scale`])
    \\ `float_value candidate = Float
          (if negative then -(&rounded * scale) else &rounded * scale)` by (
      qspecl_then [`negative`, `rounded`] mp_tac subnormal_rounding_value_signed
      \\ simp [Abbr `candidate`, Abbr `scale`, realTheory.real_div])
    \\ `(word_lsb candidate.Significand <=> ODD rounded)` by
      simp [Abbr `candidate`, wordsTheory.word_lsb_n2w]
    \\ `ulp (:52 # 11) < 2 * magnitude /\ magnitude < threshold (:52 # 11)` by (
      simp_tac (srw_ss())
        [Abbr `magnitude`, Abbr `scale`, binary_ieeeTheory.ulp_def,
         binary_ieeeTheory.ULP_def, binary_ieeeTheory.threshold_def,
         wordsTheory.INT_MAX_def, wordsTheory.INT_MIN_def,
         wordsTheory.UINT_MAX_def, wordsTheory.dimword_def]
      \\ qpat_assum `1 / 2 < &lower + error` mp_tac
      \\ qpat_assum `&lower + error < &((2 : num) ** 52)` mp_tac
      \\ CONV_TAC RealField.REAL_RAT_REDUCE_CONV
      \\ RealField.REAL_ARITH_TAC)
    \\ qsuff_tac `round roundTiesToEven
          (if negative then -magnitude else magnitude) = candidate`
    >- (strip_tac \\ simp [binary_ieeeTheory.float_round_def])
    \\ fs [Abbr `rounded`, Abbr `magnitude`]
    \\ Cases_on `negative`
    >- (
      fs []
      \\ qspecl_then [`lower`, `error`, `scale`]
           match_mp_tac round_nearest_even_negative_scaled
      \\ asm_simp_tac std_ss []
      \\ strip_tac
      \\ fs [])
    \\ fs []
    \\ qspecl_then [`lower`, `error`, `scale`]
         match_mp_tac round_nearest_even_scaled
    \\ asm_simp_tac std_ss []
    \\ strip_tac
    \\ fs [])
  \\ `rounded = 0` by (
    qspecl_then [`lower`, `error`] mp_tac nearest_even_nat_positive
    \\ simp [Abbr `rounded`])
  \\ `0 <= magnitude` by (
    simp_tac std_ss [Abbr `magnitude`]
    \\ irule realTheory.REAL_LE_MUL
    \\ conj_tac
    >- (irule realTheory.REAL_LE_ADD \\ simp [])
    \\ irule realTheory.REAL_LT_IMP_LE
    \\ simp [])
  \\ `abs magnitude = magnitude` by simp [realTheory.ABS_REFL]
  \\ `2 * magnitude <= ulp (:52 # 11)` by (
    simp_tac (srw_ss())
      [Abbr `magnitude`, Abbr `scale`, binary_ieeeTheory.ulp_def,
       binary_ieeeTheory.ULP_def, wordsTheory.INT_MAX_def,
       wordsTheory.INT_MIN_def, wordsTheory.dimword_def]
    \\ qpat_assum `~(1 / 2 < &lower + error)` mp_tac
    \\ CONV_TAC RealField.REAL_RAT_REDUCE_CONV
    \\ RealField.REAL_ARITH_TAC)
  \\ `candidate =
       (if negative then float_minus_zero (:52 # 11) else float_plus_zero (:52 # 11))` by (
    Cases_on `negative`
    \\ simp [Abbr `candidate`, binary_ieeeTheory.float_minus_zero_def,
             binary_ieeeTheory.float_plus_zero_def, binary_ieeeTheory.float_negate_def,
             EVAL ``(-1w : word1)``])
  \\ Cases_on `negative`
  \\ simp [binary_ieeeTheory.round_roundTiesToEven_is_minus_zero,
           binary_ieeeTheory.round_roundTiesToEven_is_plus_zero, realTheory.ABS_NEG]
QED

Triviality fp64_round_quantize_subnormal_nearest_signed:
  !negative exponent mantissa lower error.
    exponent < -1022 /\
    lower = Num (flr (mantissa / fp64_pow2 (-1022 - exponent) * 2 pow 52)) /\
    error = mantissa / fp64_pow2 (-1022 - exponent) * 2 pow 52 - &lower /\
    0 <= error /\ error < 1 /\ &lower + error < &((2 : num) ** 52) ==>
    fp64_round_quantize roundTiesToEven negative (exponent, mantissa) =
      (error <> 0, F, error <> 0,
       float_to_fp64 (float_round roundTiesToEven negative
         (if negative then -(mantissa * fp64_pow2 exponent)
          else mantissa * fp64_pow2 exponent)))
Proof
  qx_genl_tac [`negative`, `exponent`, `mantissa`, `lower`, `error`]
  \\ strip_tac
  \\ `(if exponent + 1023 < 0 then 0 else exponent + 1023) = (0 : int)` by
    intLib.ARITH_TAC
  \\ `lower < 2 ** 52` by (
    rewrite_tac [GSYM realTheory.REAL_LT]
    \\ RealField.REAL_ASM_ARITH_TAC)
  \\ `nearest_even_nat lower error <= 2 ** 52` by (
    qspecl_then [`lower`, `error`] mp_tac nearest_even_nat_bounds
    \\ decide_tac)
  \\ `nearest_even_nat lower error <> 2 ** 53` by (
    qpat_assum `nearest_even_nat lower error <= 2 ** 52` mp_tac
    \\ simp_tac std_ss [EVAL ``(2 : num) ** 52``, EVAL ``(2 : num) ** 53``]
    \\ rpt (pop_assum kall_tac)
    \\ decide_tac)
  \\ `&lower + error = mantissa / fp64_pow2 (-1022 - exponent) * 2 pow 52` by
    RealField.REAL_ASM_ARITH_TAC
  \\ `(&lower + error) * (1 / 2 pow 1074) = mantissa * fp64_pow2 exponent` by
    simp [fp64_subnormal_scale]
  \\ `float_round roundTiesToEven negative
        (if negative then -(mantissa * fp64_pow2 exponent)
         else mantissa * fp64_pow2 exponent) =
        (<|Sign := if negative then 1w else 0w;
           Exponent := if nearest_even_nat lower error = 2 ** 52 then 1w else 0w;
           Significand := n2w (nearest_even_nat lower error)|> : (52, 11) float)` by (
    qspecl_then [`negative`, `lower`, `error`] mp_tac subnormal_float_round_nearest_signed
    \\ asm_simp_tac std_ss [LET_THM])
  \\ `(1 / 2 < error \/ error = 1 / 2 /\ ODD lower) /\
       nearest_even_nat lower error = 2 ** 52 <=>
       nearest_even_nat lower error = 2 ** 52` by (
    Cases_on `1 / 2 < error \/ error = 1 / 2 /\ ODD lower`
    \\ asm_simp_tac std_ss [nearest_even_nat_def]
    \\ qpat_assum `lower = Num (flr _)`
         (fn lower_equation => rewrite_tac [GSYM lower_equation])
    \\ qpat_assum `lower < 2 ** 52` mp_tac
    \\ simp_tac std_ss [EVAL ``(2 : num) ** 52``]
    \\ rpt (pop_assum kall_tac)
    \\ decide_tac)
  \\ qpat_assum `(if exponent + 1023 < 0 then 0 else exponent + 1023) = 0`
       (fn biased_zero => simp_tac std_ss
         [fp64_round_quantize_def, LET_THM, binary_ieeeTheory.rounding_case_def,
          biased_zero])
  \\ qpat_assum `lower = Num (flr _)`
       (fn lower_equation => rewrite_tac [GSYM lower_equation])
  \\ qpat_assum `error = _ - &lower`
       (fn error_equation => rewrite_tac [GSYM error_equation])
  \\ rewrite_tac [GSYM nearest_even_nat_def]
  \\ qpat_assum `nearest_even_nat lower error <> 2 ** 53`
       (fn no_carry => simp_tac std_ss
         [REWRITE_RULE [EVAL ``(2 : num) ** 53``] no_carry])
  \\ qpat_assum `(_ /\ nearest_even_nat lower error = 2 ** 52) <=> _`
       (fn carry => rewrite_tac [REWRITE_RULE [EVAL ``(2 : num) ** 52``] carry])
  \\ Cases_on `nearest_even_nat lower error = 2 ** 52`
  \\ asm_simp_tac (srw_ss()) [EVAL ``(2 : num) ** 52``]
  \\ CONV_TAC RealField.REAL_RAT_REDUCE_CONV
  \\ gvs [EVAL ``(2 : num) ** 52``, EVAL ``(2 : real) pow 52``,
          EVAL ``(2047 : int) <= 0``,
          EVAL ``(2047 : int) <= 1``]
QED

Triviality round_nearest_even_carry_signed:
  !negative lower error scale (candidate : (52, 11) float).
    0 <= error /\ error < 1 /\ 0 < scale /\
    float_value candidate = Float (if negative then -(&(nearest_even_nat lower error) * scale)
           else &(nearest_even_nat lower error) * scale) /\
    &lower + error < &(nearest_even_nat lower error) /\
    candidate.Significand = 0w /\ candidate.Exponent <> 1w /\
    ULP (candidate.Exponent, (:52)) = 2 * scale /\
    ulp (:52 # 11) < 2 * ((&lower + error) * scale) /\
    (&lower + error) * scale < threshold (:52 # 11) ==>
    round roundTiesToEven
      (if negative then -((&lower + error) * scale) else (&lower + error) * scale) = candidate
Proof
  qx_genl_tac [`negative`, `lower`, `error`, `scale`, `candidate`]
  \\ strip_tac
  \\ `0 <= scale` by (irule realTheory.REAL_LT_IMP_LE \\ simp [])
  \\ `abs (&(nearest_even_nat lower error) * scale) =
         &(nearest_even_nat lower error) * scale /\
       abs ((&lower + error) * scale) = (&lower + error) * scale` by (
    simp_tac std_ss [realTheory.ABS_REFL]
    \\ conj_tac
    >- (irule realTheory.REAL_LE_MUL \\ simp [])
    \\ irule realTheory.REAL_LE_MUL
    \\ conj_tac >- (irule realTheory.REAL_LE_ADD \\ simp [])
    \\ simp [])
  \\ `(&lower + error) * scale < &(nearest_even_nat lower error) * scale` by (
    irule realTheory.REAL_LT_RMUL_IMP
    \\ asm_simp_tac std_ss [])
  \\ `2 * abs (&(nearest_even_nat lower error) * scale -
         (&lower + error) * scale) <= scale` by (
    qspecl_then [`lower`, `error`, `scale`] mp_tac nearest_even_nat_scaled_error
    \\ asm_simp_tac std_ss [])
  \\ `4 * abs (&(nearest_even_nat lower error) * scale -
         (&lower + error) * scale) <= 2 * scale` by
    RealField.REAL_ASM_ARITH_TAC
  \\ qspecl_then [`candidate`, `if negative then -((&lower + error) * scale) else (&lower + error) * scale`,
                    `if negative then -(&(nearest_even_nat lower error) * scale)
                     else &(nearest_even_nat lower error) * scale`]
       match_mp_tac binary_ieeeTheory.round_roundTiesToEven0
  \\ asm_simp_tac std_ss []
  \\ Cases_on `negative`
  \\ asm_simp_tac std_ss
       [realTheory.ABS_NEG, realTheory.REAL_SUB_NEG2, realTheory.REAL_NOT_LE]
  \\ ONCE_REWRITE_TAC [realTheory.ABS_SUB]
  \\ asm_simp_tac std_ss []
QED

Triviality normal_float_round_nearest_signed:
  !negative exponent lower error.
    0 < exponent /\ exponent < 2047 /\ 2 ** 52 <= lower /\ lower < 2 ** 53 /\
    0 <= error /\ error < 1 /\
    (nearest_even_nat lower error = 2 ** 53 ==> exponent < 2046) /\
    (&lower + error) * (2 pow exponent / 2 pow 1075) < threshold (:52 # 11) ==>
    float_round roundTiesToEven negative
      (if negative then -((&lower + error) * (2 pow exponent / 2 pow 1075)) else ((&lower + error) * (2 pow exponent / 2 pow 1075))) =
      (<|Sign := if negative then 1w else 0w;
         Exponent := if (nearest_even_nat lower error) = 2 ** 53 then n2w (exponent + 1)
                     else n2w exponent;
         Significand := if (nearest_even_nat lower error) = 2 ** 53 then 0w else n2w (nearest_even_nat lower error)|>
       : (52, 11) float)
Proof
  qx_genl_tac [`negative`, `exponent`, `lower`, `error`]
  \\ strip_tac
  \\ simp_tac std_ss [LET_THM]
  \\ qmatch_goalsub_abbrev_tac `(&lower + error) * scale`
  \\ qmatch_goalsub_abbrev_tac
       `float_round _ _ (if negative then -magnitude else magnitude)`
  \\ qabbrev_tac `rounded = nearest_even_nat lower error`
  \\ qmatch_goalsub_abbrev_tac `float_round _ _ _ = candidate`
  \\ `2 ** 52 <= rounded /\ rounded <= 2 ** 53` by (
    qspecl_then [`lower`, `error`] mp_tac nearest_even_nat_bounds
    \\ qpat_assum `2 ** 52 <= lower` mp_tac
    \\ qpat_assum `lower < 2 ** 53` mp_tac
    \\ simp_tac std_ss [Abbr `rounded`]
    \\ rpt (pop_assum kall_tac)
    \\ decide_tac)
  \\ `0 < scale` by
    simp [Abbr `scale`, realTheory.REAL_LT_DIV, realTheory.REAL_POW_LT]
  \\ `float_is_finite candidate /\ ~float_is_zero candidate /\
       ULP (candidate.Exponent, (:52)) =
         (if rounded = 2 ** 53 then 2 * scale else scale) /\
       (candidate.Significand = 0w ==> rounded = 2 ** 52 \/ rounded = 2 ** 53) /\
       (word_lsb candidate.Significand <=> ODD rounded)` by (
    qspecl_then [`negative`, `exponent`, `rounded`] mp_tac normal_candidate
    \\ simp [LET_THM, Abbr `candidate`, Abbr `scale`])
  \\ `float_value candidate = Float
        (if negative then -(&rounded * scale) else &rounded * scale)` by (
    qspecl_then [`negative`, `exponent`, `rounded`] mp_tac normal_rounding_value_signed
    \\ simp [Abbr `candidate`, Abbr `scale`])
  \\ `ulp (:52 # 11) < 2 * magnitude` by (
    simp_tac std_ss [Abbr `magnitude`, Abbr `scale`]
    \\ irule normal_scale_above_ulp
    \\ simp [])
  \\ `&((2 : num) ** 52) <= (&lower : real)` by (
    qpat_assum `2 ** 52 <= lower` mp_tac
    \\ simp [])
  \\ qsuff_tac `round roundTiesToEven
        (if negative then -magnitude else magnitude) = candidate`
  >- (strip_tac \\ simp [binary_ieeeTheory.float_round_def])
  \\ fs [Abbr `rounded`, Abbr `magnitude`]
  \\ Cases_on `nearest_even_nat lower error = 2 ** 53`
  >- (
    fs [EVAL ``(2 : num) ** 53``]
    \\ `exponent + 1 < 2048 /\ exponent + 1 <> 1` by decide_tac
    \\ `candidate.Significand = 0w /\ candidate.Exponent <> 1w` by
      simp [Abbr `candidate`, wordsTheory.n2w_11]
    \\ `&lower + 1 <= (&((2 : num) ** 53) : real)` by (
      qpat_assum `lower < _` mp_tac
      \\ simp_tac std_ss [realTheory.REAL_OF_NUM_SUC, realTheory.REAL_LE,
                            EVAL ``(2 : num) ** 53``]
      \\ decide_tac)
    \\ `&lower + error < &(nearest_even_nat lower error)` by (
      qpat_assum `nearest_even_nat lower error = _` SUBST1_TAC
      \\ qpat_assum `&lower + 1 <= &((2 : num) ** 53)` mp_tac
      \\ qpat_assum `error < 1` mp_tac
      \\ CONV_TAC RealField.REAL_RAT_REDUCE_CONV
      \\ RealField.REAL_ARITH_TAC)
    \\ qspecl_then [`negative`, `lower`, `error`, `scale`]
         match_mp_tac round_nearest_even_carry_signed
    \\ asm_simp_tac std_ss [])
  \\ fs [EVAL ``(2 : num) ** 53``]
  \\ `candidate.Significand = 0w /\ candidate.Exponent <> 1w ==>
       &(nearest_even_nat lower error) <= &lower + error` by (
    strip_tac
    \\ `nearest_even_nat lower error = 2 ** 52` by fs [EVAL ``(2 : num) ** 52``]
    \\ `&(nearest_even_nat lower error) <= (&lower : real)` by (
      asm_simp_tac std_ss [realTheory.REAL_LE]
      \\ decide_tac)
    \\ RealField.REAL_ASM_ARITH_TAC)
  \\ Cases_on `negative`
  >- (
    fs []
    \\ qspecl_then [`lower`, `error`, `scale`]
         match_mp_tac round_nearest_even_negative_scaled
    \\ asm_simp_tac std_ss [])
  \\ fs []
  \\ qspecl_then [`lower`, `error`, `scale`]
       match_mp_tac round_nearest_even_scaled
  \\ asm_simp_tac std_ss []
QED

Triviality fp64_round_quantize_normal_nearest_signed:
  !negative exponent mantissa lower error.
    -1022 <= exponent /\ exponent < 1023 /\
    lower = Num (flr (mantissa * 2 pow 52)) /\
    error = mantissa * 2 pow 52 - &lower /\
    2 ** 52 <= lower /\ lower < 2 ** 53 /\ 0 <= error /\ error < 1 ==>
    fp64_round_quantize roundTiesToEven negative (exponent, mantissa) =
      (F, F, error <> 0,
       float_to_fp64 (float_round roundTiesToEven negative
         (if negative then -(mantissa * fp64_pow2 exponent)
          else mantissa * fp64_pow2 exponent)))
Proof
  qx_genl_tac [`negative`, `exponent`, `mantissa`, `lower`, `error`]
  \\ strip_tac
  \\ qabbrev_tac `biased = Num (exponent + 1023)`
  \\ `0 < biased /\ (&biased : int) = exponent + 1023 /\
       Num (exponent + 1023 + 1) = biased + 1 /\
       (if exponent + 1023 < 0 then 0 else exponent + 1023) = exponent + 1023` by (
    qspec_then `exponent` mp_tac fp64_normal_bias
    \\ simp [Abbr `biased`])
  \\ `biased < 2046` by (
    rewrite_tac [GSYM integerTheory.INT_LT]
    \\ asm_simp_tac std_ss []
    \\ intLib.ARITH_TAC)
  \\ `exponent + 1023 <> 0 /\ ~(exponent < -1022) /\
       ~(2047 <= exponent + 1023) /\ ~(2047 <= exponent + 1023 + 1)` by
    intLib.ARITH_TAC
  \\ `biased < 2047` by decide_tac
  \\ `&lower + 1 <= (&((2 : num) ** 53) : real)` by (
    qpat_assum `lower < 2 ** 53` mp_tac
    \\ simp_tac std_ss [realTheory.REAL_OF_NUM_SUC, realTheory.REAL_LE,
                          EVAL ``(2 : num) ** 53``]
    \\ decide_tac)
  \\ `0 <= &lower + error /\ &lower + error < &((2 : num) ** 53)` by (
    `0 <= (&lower : real)` by simp []
    \\ RealField.REAL_ASM_ARITH_TAC)
  \\ `&lower + error = mantissa * 2 pow 52` by RealField.REAL_ASM_ARITH_TAC
  \\ `(&lower + error) * (2 pow biased / 2 pow 1075) =
       mantissa * fp64_pow2 exponent` by
    simp [Abbr `biased`, fp64_normal_scale]
  \\ `(&lower + error) * (2 pow biased / 2 pow 1075) < threshold (:52 # 11)` by (
    qspecl_then [`(&lower + error) * (2 pow biased / 2 pow 1075)`,
                  `largest (:52 # 11)`, `threshold (:52 # 11)`]
         match_mp_tac realTheory.REAL_LT_TRANS
    \\ conj_tac
    >- (irule normal_scale_below_largest \\ simp [])
    \\ simp [binary_ieeeTheory.largest_lt_threshold])
  \\ `float_round roundTiesToEven negative
        (if negative then -(mantissa * fp64_pow2 exponent)
         else mantissa * fp64_pow2 exponent) =
       (<|Sign := if negative then 1w else 0w;
          Exponent := if nearest_even_nat lower error = 2 ** 53 then n2w (biased + 1)
                      else n2w biased;
          Significand := if nearest_even_nat lower error = 2 ** 53 then 0w
                         else n2w (nearest_even_nat lower error)|> : (52, 11) float)` by (
    qspecl_then [`negative`, `biased`, `lower`, `error`]
         mp_tac normal_float_round_nearest_signed
    \\ asm_simp_tac std_ss [LET_THM])
  \\ `~((1 / 2 < error \/ error = 1 / 2 /\ ODD lower) /\
         nearest_even_nat lower error = 2 ** 52)` by (
    qspecl_then [`lower`, `1 / 2 < error \/ error = 1 / 2 /\ ODD lower`,
                  `(2 : num) ** 52`] mp_tac round_increment_not_lower
    \\ asm_simp_tac std_ss [GSYM nearest_even_nat_def])
  \\ `(1 / 2 < error \/ error = 1 / 2 /\ ODD lower) /\
       nearest_even_nat lower error = 2 ** 53 <=>
       nearest_even_nat lower error = 2 ** 53` by (
    qspecl_then [`lower`, `1 / 2 < error \/ error = 1 / 2 /\ ODD lower`,
                  `(2 : num) ** 53`] mp_tac round_increment_reaches_upper
    \\ asm_simp_tac std_ss [GSYM nearest_even_nat_def])
  \\ `(n2w ((2 : num) ** 52) : 52 word) = 0w` by
    simp [wordsTheory.n2w_11, wordsTheory.dimword_def]
  \\ qpat_assum `(if exponent + 1023 < 0 then 0 else exponent + 1023) = _`
       (fn normal_bias => simp_tac std_ss
         [fp64_round_quantize_def, LET_THM, binary_ieeeTheory.rounding_case_def,
          normal_bias])
  \\ qpat_assum `exponent + 1023 <> 0`
       (fn normal_nonzero => simp_tac std_ss [normal_nonzero])
  \\ qpat_assum `lower = Num (flr _)`
       (fn lower_equation => rewrite_tac [GSYM lower_equation])
  \\ qpat_assum `error = _ - &lower`
       (fn error_equation => rewrite_tac [GSYM error_equation])
  \\ rewrite_tac [GSYM nearest_even_nat_def]
  \\ `SUC lower <> 2 ** 52` by decide_tac
  \\ qpat_assum `~(_ /\ nearest_even_nat lower error = 2 ** 52)`
       (fn not_lower => simp_tac std_ss
         [REWRITE_RULE [EVAL ``(2 : num) ** 52``] not_lower])
  \\ qpat_assum `SUC lower <> 2 ** 52`
       (fn increment_not_lower => simp_tac std_ss
         [REWRITE_RULE [EVAL ``(2 : num) ** 52``] increment_not_lower])
  \\ qpat_assum `(_ /\ nearest_even_nat lower error = 2 ** 53) <=> _`
       (fn carry => rewrite_tac [REWRITE_RULE [EVAL ``(2 : num) ** 53``] carry])
  \\ qpat_assum `float_round roundTiesToEven negative _ = _`
       SUBST1_TAC
  \\ Cases_on `nearest_even_nat lower error = 2 ** 53`
  \\ asm_simp_tac std_ss [EVAL ``(2 : num) ** 52``, EVAL ``(2 : num) ** 53``]
  \\ qpat_assum `(n2w ((2 : num) ** 52) : 52 word) = 0w`
       (fn significand_zero => rewrite_tac
         [REWRITE_RULE [EVAL ``(2 : num) ** 52``] significand_zero])
  \\ gvs [Abbr `biased`, EVAL ``(2 : num) ** 52``, EVAL ``(2 : num) ** 53``,
          EVAL ``(2 : real) pow 52``]
QED

Triviality nearest_even_nat_below_even_boundary:
  !lower error boundary.
    0 <= error /\ error < 1 /\ EVEN boundary /\
    nearest_even_nat lower error < boundary ==>
    &lower + error < &boundary - 1 / 2
Proof
  qx_genl_tac [`lower`, `error`, `boundary`]
  \\ strip_tac
  \\ qspecl_then [`lower`, `error`] mp_tac nearest_even_nat_error
  \\ impl_tac >- simp []
  \\ disch_then strip_assume_tac
  \\ `&(nearest_even_nat lower error) + 1 <= (&boundary : real)` by (
    simp_tac std_ss [realTheory.REAL_OF_NUM_SUC, realTheory.REAL_LE]
    \\ decide_tac)
  \\ `-(1 / 2) <= &(nearest_even_nat lower error) - (&lower + error) /\
       &(nearest_even_nat lower error) - (&lower + error) <= 1 / 2` by
    fs [realTheory.ABS_BOUNDS]
  \\ CCONTR_TAC
  \\ `&(nearest_even_nat lower error) + 1 = (&boundary : real) /\
       &(nearest_even_nat lower error) - (&lower + error) = -(1 / 2)` by
    RealField.REAL_ASM_ARITH_TAC
  \\ `SUC (nearest_even_nat lower error) = boundary` by (
    qpat_assum `&(nearest_even_nat lower error) + 1 = (&boundary : real)` mp_tac
    \\ simp_tac std_ss [realTheory.REAL_OF_NUM_SUC, realTheory.REAL_INJ])
  \\ `ODD (nearest_even_nat lower error)` by (
    qpat_assum `EVEN boundary` mp_tac
    \\ qpat_assum `SUC (nearest_even_nat lower error) = boundary`
         (fn adjacent => rewrite_tac [GSYM adjacent])
    \\ simp_tac std_ss [arithmeticTheory.EVEN, arithmeticTheory.EVEN_ODD])
  \\ `abs (&(nearest_even_nat lower error) - (&lower + error)) = 1 / 2` by (
    qpat_assum `&(nearest_even_nat lower error) - (&lower + error) = _`
      SUBST1_TAC
    \\ CONV_TAC RealField.REAL_RAT_REDUCE_CONV)
  \\ fs []
QED

Triviality nearest_even_nat_reaches_even_boundary:
  !lower error boundary.
    0 <= error /\ error < 1 /\ EVEN boundary /\ lower < boundary ==>
    (nearest_even_nat lower error = boundary <=>
     &boundary - 1 / 2 <= &lower + error)
Proof
  qx_genl_tac [`lower`, `error`, `boundary`]
  \\ strip_tac
  \\ `nearest_even_nat lower error <= boundary` by (
    qspecl_then [`lower`, `error`] mp_tac nearest_even_nat_bounds
    \\ decide_tac)
  \\ qspecl_then [`lower`, `error`] mp_tac nearest_even_nat_error
  \\ impl_tac >- simp []
  \\ disch_then strip_assume_tac
  \\ eq_tac
  >- (
    strip_tac \\ gvs [realTheory.ABS_BOUNDS]
    \\ RealField.REAL_ASM_ARITH_TAC)
  \\ strip_tac \\ CCONTR_TAC
  \\ `nearest_even_nat lower error < boundary` by decide_tac
  \\ qspecl_then [`lower`, `error`, `boundary`]
       mp_tac nearest_even_nat_below_even_boundary
  \\ impl_tac >- simp []
  \\ RealField.REAL_ASM_ARITH_TAC
QED

Triviality fp64_threshold_top_scale:
  threshold (:52 # 11) =
    (&((2 : num) ** 53) - 1 / 2) * (2 pow 2046 / 2 pow 1075)
Proof
  simp [binary_ieeeTheory.threshold_def, wordsTheory.UINT_MAX_def,
        wordsTheory.INT_MAX_def, wordsTheory.dimword_def]
  \\ CONV_TAC RealField.REAL_RAT_REDUCE_CONV
QED

Triviality float_round_nearest_infinite_signed:
  !negative magnitude.
    threshold (:52 # 11) <= magnitude ==>
    float_round roundTiesToEven negative
      (if negative then -magnitude else magnitude) =
      (<|Sign := if negative then 1w else 0w;
         Exponent := 2047w; Significand := 0w|> : (52, 11) float)
Proof
  qx_genl_tac [`negative`, `magnitude`] \\ strip_tac
  \\ Cases_on `negative`
  >- (
    `(round roundTiesToEven (-magnitude) : (52,11) float) =
     float_minus_infinity (:52 # 11)` by (
      irule binary_ieeeTheory.round_roundTiesToEven_minus_infinity
      \\ RealField.REAL_ASM_ARITH_TAC)
    \\ `float_round roundTiesToEven T (-magnitude) =
         float_minus_infinity (:52 # 11)` by (
      irule binary_ieeeTheory.float_round_minus_infinity \\ simp [])
    \\ simp [binary_ieeeTheory.float_minus_infinity, wordsTheory.UINT_MAX_def,
             wordsTheory.dimword_def, EVAL ``(-1w : word11)``])
  \\ `(round roundTiesToEven magnitude : (52,11) float) =
   float_plus_infinity (:52 # 11)` by (
    irule binary_ieeeTheory.round_roundTiesToEven_plus_infinity \\ simp [])
  \\ `float_round roundTiesToEven F magnitude =
       float_plus_infinity (:52 # 11)` by (
    irule binary_ieeeTheory.float_round_plus_infinity \\ simp [])
  \\ simp [binary_ieeeTheory.float_plus_infinity_def, wordsTheory.UINT_MAX_def,
           wordsTheory.dimword_def, EVAL ``(-1w : word11)``]
QED

Triviality normal_float_round_nearest_top_signed:
  !negative lower error.
    2 ** 52 <= lower /\ lower < 2 ** 53 /\
    0 <= error /\ error < 1 ==>
    float_round roundTiesToEven negative
      (if negative then -((&lower + error) * (2 pow 2046 / 2 pow 1075)) else ((&lower + error) * (2 pow 2046 / 2 pow 1075))) =
      (<|Sign := if negative then 1w else 0w;
         Exponent := if (nearest_even_nat lower error) = 2 ** 53 then 2047w else 2046w;
         Significand := if (nearest_even_nat lower error) = 2 ** 53 then 0w else n2w (nearest_even_nat lower error)|>
       : (52, 11) float)
Proof
  qx_genl_tac [`negative`, `lower`, `error`] \\ strip_tac
  \\ simp_tac std_ss [LET_THM]
  \\ qabbrev_tac `scale = (2 : real) pow 2046 / 2 pow 1075`
  \\ `0 < scale` by
    simp [Abbr `scale`, realTheory.REAL_LT_DIV, realTheory.REAL_POW_LT]
  \\ `nearest_even_nat lower error = 2 ** 53 <=>
       threshold (:52 # 11) <= (&lower + error) * scale` by (
    `EVEN ((2 : num) ** 53)` by simp []
    \\ qspecl_then [`lower`, `error`, `(2 : num) ** 53`]
         mp_tac nearest_even_nat_reaches_even_boundary
    \\ asm_simp_tac std_ss
         [fp64_threshold_top_scale, Abbr `scale`, realTheory.REAL_LE_RMUL,
          realTheory.REAL_LT_DIV, realTheory.REAL_POW_LT])
  \\ Cases_on `nearest_even_nat lower error = 2 ** 53`
  >- (
    gvs [EVAL ``(2 : num) ** 53``]
    \\ irule float_round_nearest_infinite_signed \\ simp [])
  \\ gvs [realTheory.REAL_NOT_LE, EVAL ``(2 : num) ** 53``]
  \\ qspecl_then [`negative`, `2046`, `lower`, `error`]
       mp_tac normal_float_round_nearest_signed
  \\ simp [LET_THM, Abbr `scale`]
QED

Triviality fp64_round_quantize_top_nearest_signed:
  !negative mantissa lower error.
    lower = Num (flr (mantissa * 2 pow 52)) /\
    error = mantissa * 2 pow 52 - &lower /\
    2 ** 52 <= lower /\ lower < 2 ** 53 /\ 0 <= error /\ error < 1 ==>
    fp64_round_quantize roundTiesToEven negative (1023, mantissa) =
      (F, nearest_even_nat lower error = 2 ** 53,
       error <> 0 \/ nearest_even_nat lower error = 2 ** 53,
       float_to_fp64 (float_round roundTiesToEven negative
         (if negative then -(mantissa * fp64_pow2 1023)
          else mantissa * fp64_pow2 1023)))
Proof
  qx_genl_tac [`negative`, `mantissa`, `lower`, `error`] \\ strip_tac
  \\ `&lower + error = mantissa * 2 pow 52` by RealField.REAL_ASM_ARITH_TAC
  \\ `(&lower + error) * (2 pow 2046 / 2 pow 1075) =
       mantissa * fp64_pow2 1023` by (
    qspecl_then [`1023`, `mantissa`] mp_tac fp64_normal_scale \\ simp [])
  \\ `float_round roundTiesToEven negative
        (if negative then -(mantissa * fp64_pow2 1023)
         else mantissa * fp64_pow2 1023) =
       (<|Sign := if negative then 1w else 0w;
          Exponent := if nearest_even_nat lower error = 2 ** 53
                      then 2047w else 2046w;
          Significand := if nearest_even_nat lower error = 2 ** 53
                         then 0w else n2w (nearest_even_nat lower error)|>
        : (52, 11) float)` by (
    qspecl_then [`negative`, `lower`, `error`]
         mp_tac normal_float_round_nearest_top_signed
    \\ asm_simp_tac std_ss [LET_THM])
  \\ `~((1 / 2 < error \/ error = 1 / 2 /\ ODD lower) /\
         nearest_even_nat lower error = 2 ** 52)` by (
    qspecl_then [`lower`, `1 / 2 < error \/ error = 1 / 2 /\ ODD lower`,
                  `(2 : num) ** 52`] mp_tac round_increment_not_lower
    \\ asm_simp_tac std_ss [GSYM nearest_even_nat_def])
  \\ `(1 / 2 < error \/ error = 1 / 2 /\ ODD lower) /\
       nearest_even_nat lower error = 2 ** 53 <=>
       nearest_even_nat lower error = 2 ** 53` by (
    qspecl_then [`lower`, `1 / 2 < error \/ error = 1 / 2 /\ ODD lower`,
                  `(2 : num) ** 53`] mp_tac round_increment_reaches_upper
    \\ asm_simp_tac std_ss [GSYM nearest_even_nat_def])
  \\ simp_tac (srw_ss()) [fp64_round_quantize_def, LET_THM]
  \\ qpat_assum `lower = Num (flr _)`
       (fn lower_equation => rewrite_tac [GSYM lower_equation])
  \\ qpat_assum `error = _ - &lower`
       (fn error_equation => rewrite_tac [GSYM error_equation])
  \\ rewrite_tac [GSYM nearest_even_nat_def]
  \\ `SUC lower <> 2 ** 52` by decide_tac
  \\ qpat_assum `~(_ /\ nearest_even_nat lower error = 2 ** 52)`
       (fn not_lower => simp_tac std_ss
         [REWRITE_RULE [EVAL ``(2 : num) ** 52``] not_lower])
  \\ qpat_assum `SUC lower <> 2 ** 52`
       (fn increment_not_lower => simp_tac std_ss
         [REWRITE_RULE [EVAL ``(2 : num) ** 52``] increment_not_lower])
  \\ qpat_assum `(_ /\ nearest_even_nat lower error = 2 ** 53) <=> _`
       (fn carry => rewrite_tac [REWRITE_RULE [EVAL ``(2 : num) ** 53``] carry])
  \\ qpat_assum `float_round roundTiesToEven negative _ = _`
       SUBST1_TAC
  \\ `(mantissa * 2 pow 52 = &lower) <=> error = 0` by (
    qpat_assum `error = _ - &lower` mp_tac
    \\ rpt (pop_assum kall_tac) \\ RealField.REAL_ASM_ARITH_TAC)
  \\ `nearest_even_nat lower 0 = lower` by (
    rpt (pop_assum kall_tac) \\ simp_tac std_ss [nearest_even_nat_def]
    \\ CONV_TAC RealField.REAL_RAT_REDUCE_CONV)
  \\ qpat_x_assum `lower = Num (flr _)` kall_tac
  \\ qpat_x_assum `error = _ - &lower` kall_tac
  \\ qpat_x_assum `&lower + error = _` kall_tac
  \\ qpat_x_assum `(_ + error) * _ = _` kall_tac
  \\ qpat_x_assum `float_round _ _ _ = _` kall_tac
  \\ qpat_x_assum `~(_ /\ nearest_even_nat lower error = 2 ** 52)` kall_tac
  \\ qpat_x_assum `(_ /\ nearest_even_nat lower error = 2 ** 53) <=> _` kall_tac
  \\ qpat_x_assum `SUC lower <> _` kall_tac
  \\ Cases_on `nearest_even_nat lower error = 2 ** 53`
  \\ gvs [EVAL ``(2 : num) ** 53``, LET_THM]
  \\ CCONTR_TAC \\ gvs []
QED

Triviality fp64_threshold_below_power_1024:
  threshold (:52 # 11) < fp64_pow2 1024
Proof
  simp [fp64_threshold_top_scale, fp64_pow2_def]
  \\ CONV_TAC RealField.REAL_RAT_REDUCE_CONV
QED

Triviality normalized_float_round_nearest_large_signed:
  !negative exponent mantissa.
    1024 <= exponent /\ 1 <= mantissa ==>
    float_round roundTiesToEven negative
      (if negative then -(mantissa * fp64_pow2 exponent)
       else mantissa * fp64_pow2 exponent) =
      (<|Sign := if negative then 1w else 0w;
         Exponent := 2047w; Significand := 0w|> : (52, 11) float)
Proof
  qx_genl_tac [`negative`, `exponent`, `mantissa`] \\ strip_tac
  \\ `0 <= fp64_pow2 exponent` by
    metis_tac [fp64_pow2_positive, realTheory.REAL_LT_IMP_LE]
  \\ `fp64_pow2 1024 <= fp64_pow2 exponent` by
    (irule fp64_pow2_monotone \\ simp [])
  \\ `fp64_pow2 exponent <= mantissa * fp64_pow2 exponent` by (
    qspecl_then [`fp64_pow2 exponent`, `1`, `mantissa`]
         mp_tac realTheory.REAL_LE_RMUL1 \\ simp [])
  \\ irule float_round_nearest_infinite_signed
  \\ assume_tac fp64_threshold_below_power_1024
  \\ RealField.REAL_ASM_ARITH_TAC
QED

Triviality fp64_round_quantize_large_nearest_signed:
  !negative exponent mantissa lower.
    1024 <= exponent /\ 1 <= mantissa /\
    lower = Num (flr (mantissa * 2 pow 52)) /\ 2 ** 52 <= lower ==>
    fp64_round_quantize roundTiesToEven negative (exponent, mantissa) =
      (F, T, T, float_to_fp64 (float_round roundTiesToEven negative
         (if negative then -(mantissa * fp64_pow2 exponent)
          else mantissa * fp64_pow2 exponent)))
Proof
  qx_genl_tac [`negative`, `exponent`, `mantissa`, `lower`] \\ strip_tac
  \\ `~(exponent + 1023 < 0) /\ exponent + 1023 <> 0 /\
       ~(exponent < -1022) /\ 2047 <= exponent + 1023 /\
       2047 <= exponent + 1023 + 1` by intLib.ARITH_TAC
  \\ `SUC lower <> 2 ** 52` by decide_tac
  \\ `float_round roundTiesToEven negative
        (if negative then -(mantissa * fp64_pow2 exponent)
         else mantissa * fp64_pow2 exponent) =
       (<|Sign := if negative then 1w else 0w;
          Exponent := 2047w; Significand := 0w|> : (52,11) float)` by (
    irule normalized_float_round_nearest_large_signed \\ simp [])
  \\ asm_simp_tac std_ss [fp64_round_quantize_def, LET_THM,
                            binary_ieeeTheory.rounding_case_def]
  \\ qpat_assum `lower = Num (flr _)`
       (fn lower_equation => rewrite_tac [GSYM lower_equation])
  \\ qabbrev_tac `error = mantissa * 2 pow 52 - &lower`
  \\ qpat_x_assum `lower = Num (flr _)` kall_tac
  \\ RULE_ASSUM_TAC (REWRITE_RULE
       [EVAL ``(2 : num) ** 52``, EVAL ``(2 : num) ** 53``])
  \\ Cases_on `1 / 2 < error \/ error = 1 / 2 /\ ODD lower`
  \\ asm_simp_tac std_ss []
  \\ Cases_on `SUC lower = 2 ** 53`
  \\ asm_simp_tac std_ss [EVAL ``(2 : num) ** 53``]
  \\ fs [EVAL ``(2 : num) ** 53``]
QED

Triviality nearest_even_nat_zero:
  !lower. nearest_even_nat lower 0 = lower
Proof
  gen_tac \\ simp_tac std_ss [nearest_even_nat_def]
  \\ CONV_TAC RealField.REAL_RAT_REDUCE_CONV
QED

Triviality nearest_even_nat_exact:
  !lower error.
    0 <= error /\ error < 1 ==>
    (&(nearest_even_nat lower error) = &lower + error <=> error = 0)
Proof
  qx_genl_tac [`lower`, `error`] \\ strip_tac
  \\ qspecl_then [`lower`, `nearest_even_nat lower error`, `error`]
       mp_tac integer_unit_interval_exact
  \\ simp [nearest_even_nat_bounds]
  \\ Cases_on `error = 0`
  \\ simp [nearest_even_nat_zero]
QED

Triviality nearest_even_signed_precision:
  !negative lower error scale (candidate : (52, 11) float).
    0 <= error /\ error < 1 /\ 0 < scale /\
    float_value candidate =
      Float (if negative then -(&(nearest_even_nat lower error) * scale)
             else &(nearest_even_nat lower error) * scale) ==>
    (float_value candidate =
      Float (if negative then -((&lower + error) * scale)
             else (&lower + error) * scale) <=> error = 0)
Proof
  qx_genl_tac [`negative`, `lower`, `error`, `scale`, `candidate`]
  \\ strip_tac
  \\ `scale <> 0` by RealField.REAL_ASM_ARITH_TAC
  \\ Cases_on `negative`
  \\ gvs [realTheory.REAL_EQ_RMUL, nearest_even_nat_exact]
QED

Definition fp64_nearest_result_def:
  fp64_nearest_result negative source =
    let (ieee, result) =
      (float_round_with_flags roundTiesToEven negative source : flags # (52,11) float)
    in (ieee.Underflow_BeforeRounding, ieee.Overflow, ieee.Precision, float_to_fp64 result)
End

Triviality fp64_round_quantize_subnormal_nearest_flags:
  !negative exponent mantissa.
    exponent < -1022 /\ 1 <= mantissa /\ mantissa < 2 ==>
    fp64_round_quantize roundTiesToEven negative (exponent, mantissa) =
      fp64_nearest_result negative
        (if negative then -(mantissa * fp64_pow2 exponent) else mantissa * fp64_pow2 exponent)
Proof
  PURE_REWRITE_TAC [fp64_nearest_result_def] >>
  qx_genl_tac [`negative`, `exponent`, `mantissa`] \\ strip_tac
  \\ qspecl_then [`exponent`, `mantissa`] mp_tac fp64_subnormal_scaled_floor
  \\ impl_tac >- simp []
  \\ simp_tac std_ss [LET_THM] \\ strip_tac
  \\ qabbrev_tac `scaled = mantissa / fp64_pow2 (-1022 - exponent) * 2 pow 52`
  \\ qabbrev_tac `lower = Num (flr scaled)`
  \\ qabbrev_tac `error = scaled - &lower`
  \\ qabbrev_tac `source = if negative then -(mantissa * fp64_pow2 exponent)
                             else mantissa * fp64_pow2 exponent`
  \\ qabbrev_tac
       `result = (float_round roundTiesToEven negative source : (52,11) float)`
  \\ `&lower + error = scaled` by
    (simp_tac std_ss [Abbr `error`] \\ RealField.REAL_ARITH_TAC)
  \\ `scaled * (1 / 2 pow 1074) = mantissa * fp64_pow2 exponent` by
    simp [Abbr `scaled`, fp64_subnormal_scale]
  \\ `result =
       (<|Sign := if negative then 1w else 0w;
          Exponent := if nearest_even_nat lower error = 2 ** 52 then 1w else 0w;
          Significand := n2w (nearest_even_nat lower error)|> : (52,11) float)` by (
    qspecl_then [`negative`, `lower`, `error`]
         mp_tac subnormal_float_round_nearest_signed
    \\ asm_simp_tac std_ss
         [LET_THM, Abbr `source`, Abbr `result`, EVAL ``(2 : num) ** 52``])
  \\ `nearest_even_nat lower error <= 2 ** 52` by (
    qspecl_then [`lower`, `error`] mp_tac nearest_even_nat_bounds
    \\ simp_tac std_ss [EVAL ``(2 : num) ** 52``]
    \\ decide_tac)
  \\ `float_value result =
       Float (if negative then -(&(nearest_even_nat lower error) * (1 / 2 pow 1074))
              else &(nearest_even_nat lower error) * (1 / 2 pow 1074))` by (
    qspecl_then [`negative`, `nearest_even_nat lower error`]
         mp_tac subnormal_rounding_value_signed
    \\ asm_simp_tac std_ss [realTheory.real_div, realTheory.REAL_MUL_LID])
  \\ `(float_value result = Float source) <=> error = 0` by (
    qspecl_then [`negative`, `lower`, `error`, `1 / 2 pow 1074`, `result`]
         mp_tac nearest_even_signed_precision
    \\ `0 < (1 : real) / 2 pow 1074` by
      simp [realTheory.REAL_LT_DIV, realTheory.REAL_POW_LT]
    \\ asm_simp_tac std_ss [Abbr `source`])
  \\ `fp64_round_quantize roundTiesToEven negative (exponent,mantissa) =
       (error <> 0, F, error <> 0, float_to_fp64 result)` by (
    qspecl_then [`negative`, `exponent`, `mantissa`, `lower`, `error`]
         mp_tac fp64_round_quantize_subnormal_nearest_signed
    \\ impl_tac
    >- fs [Abbr `lower`, Abbr `scaled`, Abbr `error`, EVAL ``(2 : num) ** 52``]
    \\ asm_simp_tac std_ss [Abbr `result`, Abbr `source`])
  \\ `abs source < 2 / 2 pow (INT_MAX (:11)) /\
         ~(2 pow (INT_MIN (:11)) <= abs source)` by (
    `~(1024 <= exponent)` by intLib.ARITH_TAC
    \\ qspecl_then [`negative`, `exponent`, `mantissa`] mp_tac normalized_fp64_source
    \\ asm_simp_tac std_ss [LET_THM, Abbr `source`])
  \\ qunabbrev_tac `result`
  \\ asm_simp_tac (srw_ss())
       [binary_ieeeTheory.float_round_with_flags_def, LET_THM,
        binary_ieeeTheory.float_is_infinite_def]
  \\ RULE_ASSUM_TAC (REWRITE_RULE
       [EVAL ``words$INT_MAX (:11)``, EVAL ``words$INT_MIN (:11)``])
  \\ asm_simp_tac std_ss []
QED

Triviality normal_float_value_nearest_signed:
  !negative exponent lower error.
    0 < exponent /\ exponent < 2047 /\
    2 ** 52 <= lower /\ lower < 2 ** 53 /\ 0 <= error /\ error < 1 /\
    (nearest_even_nat lower error = 2 ** 53 ==> exponent < 2046) /\
    (&lower + error) * (2 pow exponent / 2 pow 1075) < threshold (:52 # 11) ==>
    float_value (float_round roundTiesToEven negative
      (if negative then -((&lower + error) * (2 pow exponent / 2 pow 1075)) else ((&lower + error) * (2 pow exponent / 2 pow 1075))) : (52,11) float) =
    Float (if negative then
             -(&(nearest_even_nat lower error) * (2 pow exponent / 2 pow 1075))
           else &(nearest_even_nat lower error) * (2 pow exponent / 2 pow 1075))
Proof
  qx_genl_tac [`negative`, `exponent`, `lower`, `error`] \\ strip_tac
  \\ `2 ** 52 <= nearest_even_nat lower error /\
       nearest_even_nat lower error <= 2 ** 53` by (
    qspecl_then [`lower`, `error`] mp_tac nearest_even_nat_bounds
    \\ decide_tac)
  \\ qspecl_then [`negative`, `exponent`, `lower`, `error`]
       mp_tac normal_float_round_nearest_signed
  \\ impl_tac >- simp []
  \\ simp_tac std_ss [LET_THM] \\ strip_tac
  \\ qspecl_then [`negative`, `exponent`, `nearest_even_nat lower error`]
       mp_tac normal_rounding_value_signed
  \\ asm_simp_tac std_ss []
QED

Triviality fp64_power_1023_below_threshold:
  fp64_pow2 1023 < threshold (:52 # 11)
Proof
  simp [fp64_threshold_top_scale, fp64_pow2_def]
  \\ CONV_TAC RealField.REAL_RAT_REDUCE_CONV
QED

Triviality fp64_round_quantize_normal_nearest_flags:
  !negative exponent mantissa.
    -1022 <= exponent /\ exponent < 1023 /\
    1 <= mantissa /\ mantissa < 2 ==>
    fp64_round_quantize roundTiesToEven negative (exponent, mantissa) =
      fp64_nearest_result negative
        (if negative then -(mantissa * fp64_pow2 exponent) else mantissa * fp64_pow2 exponent)
Proof
  PURE_REWRITE_TAC [fp64_nearest_result_def] >>
  qx_genl_tac [`negative`, `exponent`, `mantissa`] \\ strip_tac
  \\ qspec_then `mantissa` mp_tac fp64_normal_scaled_floor
  \\ impl_tac >- simp []
  \\ simp_tac std_ss [LET_THM] \\ strip_tac
  \\ qabbrev_tac `lower = Num (flr (mantissa * 2 pow 52))`
  \\ qabbrev_tac `error = mantissa * 2 pow 52 - &lower`
  \\ qabbrev_tac `biased = Num (exponent + 1023)`
  \\ `0 < biased /\ (&biased : int) = exponent + 1023` by (
    qspec_then `exponent` mp_tac fp64_normal_bias
    \\ asm_simp_tac std_ss [Abbr `biased`])
  \\ `biased < 2046` by (
    rewrite_tac [GSYM integerTheory.INT_LT]
    \\ asm_simp_tac std_ss [] \\ intLib.ARITH_TAC)
  \\ `biased < 2047` by decide_tac
  \\ qabbrev_tac `scale = (2 : real) pow biased / 2 pow 1075`
  \\ qabbrev_tac `source = if negative then -(mantissa * fp64_pow2 exponent)
                             else mantissa * fp64_pow2 exponent`
  \\ qabbrev_tac
       `result = (float_round roundTiesToEven negative source : (52,11) float)`
  \\ `&lower + error = mantissa * 2 pow 52` by
    (simp_tac std_ss [Abbr `error`] \\ RealField.REAL_ARITH_TAC)
  \\ `(&lower + error) * scale = mantissa * fp64_pow2 exponent` by
    simp [Abbr `scale`, Abbr `biased`, fp64_normal_scale]
  \\ `mantissa * fp64_pow2 exponent < fp64_pow2 1023` by (
    qspecl_then [`exponent`, `mantissa`, `1023`] mp_tac normalized_pow2_threshold
    \\ simp [])
  \\ `mantissa * fp64_pow2 exponent < threshold (:52 # 11)` by
    metis_tac [fp64_power_1023_below_threshold, realTheory.REAL_LT_TRANS]
  \\ `0 < scale` by
    simp [Abbr `scale`, realTheory.REAL_LT_DIV, realTheory.REAL_POW_LT]
  \\ `float_value result =
       Float (if negative then -(&(nearest_even_nat lower error) * scale)
              else &(nearest_even_nat lower error) * scale)` by (
    qunabbrev_tac `scale`
    \\ qspecl_then [`negative`, `biased`, `lower`, `error`]
         mp_tac normal_float_value_nearest_signed
    \\ impl_tac
    >- asm_simp_tac std_ss [EVAL ``(2 : num) ** 52``, EVAL ``(2 : num) ** 53``]
    \\ asm_simp_tac std_ss [LET_THM, Abbr `result`, Abbr `source`])
  \\ `(float_value result = Float source) <=> error = 0` by (
    qspecl_then [`negative`, `lower`, `error`, `scale`, `result`]
         mp_tac nearest_even_signed_precision
    \\ asm_simp_tac std_ss [Abbr `source`])
  \\ `fp64_round_quantize roundTiesToEven negative (exponent,mantissa) =
       (F, F, error <> 0, float_to_fp64 result)` by (
    qspecl_then [`negative`, `exponent`, `mantissa`, `lower`, `error`]
         mp_tac fp64_round_quantize_normal_nearest_signed
    \\ impl_tac
    >- fs [Abbr `lower`, Abbr `error`,
           EVAL ``(2 : num) ** 52``, EVAL ``(2 : num) ** 53``]
    \\ asm_simp_tac std_ss [Abbr `result`, Abbr `source`])
  \\ `~(abs source < 2 / 2 pow (INT_MAX (:11))) /\
       ~(2 pow (INT_MIN (:11)) <= abs source)` by (
    `~(exponent < -1022) /\ ~(1024 <= exponent)` by intLib.ARITH_TAC
    \\ qspecl_then [`negative`, `exponent`, `mantissa`] mp_tac normalized_fp64_source
    \\ asm_simp_tac std_ss [LET_THM, Abbr `source`])
  \\ qunabbrev_tac `result`
  \\ asm_simp_tac (srw_ss())
       [binary_ieeeTheory.float_round_with_flags_def, LET_THM,
        binary_ieeeTheory.float_is_infinite_def]
  \\ RULE_ASSUM_TAC (REWRITE_RULE
       [EVAL ``words$INT_MAX (:11)``, EVAL ``words$INT_MIN (:11)``])
  \\ asm_simp_tac std_ss []
QED

Triviality fp64_round_quantize_large_nearest_flags:
  !negative exponent mantissa.
    1024 <= exponent /\ 1 <= mantissa /\ mantissa < 2 ==>
    fp64_round_quantize roundTiesToEven negative (exponent, mantissa) =
      fp64_nearest_result negative
        (if negative then -(mantissa * fp64_pow2 exponent) else mantissa * fp64_pow2 exponent)
Proof
  PURE_REWRITE_TAC [fp64_nearest_result_def] >>
  qx_genl_tac [`negative`, `exponent`, `mantissa`] \\ strip_tac
  \\ simp_tac std_ss [LET_THM]
  \\ qabbrev_tac `source = if negative then -(mantissa * fp64_pow2 exponent)
                             else mantissa * fp64_pow2 exponent`
  \\ qabbrev_tac
       `result = (float_round roundTiesToEven negative source : (52,11) float)`
  \\ `2 ** 52 <= Num (flr (mantissa * 2 pow 52))` by (
    qspec_then `mantissa` mp_tac fp64_normal_scaled_floor
    \\ impl_tac >- simp []
    \\ simp_tac std_ss [LET_THM])
  \\ `result =
       (<|Sign := if negative then 1w else 0w;
          Exponent := 2047w; Significand := 0w|> : (52,11) float)` by (
    qspecl_then [`negative`, `exponent`, `mantissa`]
         mp_tac normalized_float_round_nearest_large_signed
    \\ asm_simp_tac std_ss [Abbr `result`, Abbr `source`])
  \\ `float_value result = Infinity` by
    simp [binary_ieeeTheory.float_value_def, EVAL ``(-1w : word11)``]
  \\ `fp64_round_quantize roundTiesToEven negative (exponent,mantissa) =
       (F, T, T, float_to_fp64 result)` by (
    qspecl_then [`negative`, `exponent`, `mantissa`,
                  `Num (flr (mantissa * 2 pow 52))`]
         mp_tac fp64_round_quantize_large_nearest_signed
    \\ asm_simp_tac std_ss [Abbr `result`, Abbr `source`])
  \\ `~(abs source < 2 / 2 pow (INT_MAX (:11)))` by (
    `~(exponent < -1022)` by intLib.ARITH_TAC
    \\ qspecl_then [`negative`, `exponent`, `mantissa`] mp_tac normalized_fp64_source
    \\ asm_simp_tac std_ss [LET_THM, Abbr `source`])
  \\ qunabbrev_tac `result`
  \\ asm_simp_tac (srw_ss())
       [binary_ieeeTheory.float_round_with_flags_def, LET_THM,
        binary_ieeeTheory.float_is_infinite_def]
  \\ RULE_ASSUM_TAC (REWRITE_RULE
       [EVAL ``words$INT_MAX (:11)``, EVAL ``words$INT_MIN (:11)``])
  \\ asm_simp_tac std_ss []
QED

Triviality fp64_round_quantize_top_nearest_flags:
  !negative mantissa.
    1 <= mantissa /\ mantissa < 2 ==>
    fp64_round_quantize roundTiesToEven negative (1023, mantissa) =
      fp64_nearest_result negative
        (if negative then -(mantissa * fp64_pow2 1023) else mantissa * fp64_pow2 1023)
Proof
  PURE_REWRITE_TAC [fp64_nearest_result_def] >>
  qx_genl_tac [`negative`, `mantissa`] \\ strip_tac
  \\ qspec_then `mantissa` mp_tac fp64_normal_scaled_floor
  \\ impl_tac >- simp []
  \\ simp_tac std_ss [LET_THM] \\ strip_tac
  \\ qabbrev_tac `lower = Num (flr (mantissa * 2 pow 52))`
  \\ qabbrev_tac `error = mantissa * 2 pow 52 - &lower`
  \\ qabbrev_tac `scale = (2 : real) pow 2046 / 2 pow 1075`
  \\ qabbrev_tac `source = if negative then -(mantissa * fp64_pow2 1023)
                             else mantissa * fp64_pow2 1023`
  \\ qabbrev_tac
       `result = (float_round roundTiesToEven negative source : (52,11) float)`
  \\ `&lower + error = mantissa * 2 pow 52` by
    (simp_tac std_ss [Abbr `error`] \\ RealField.REAL_ARITH_TAC)
  \\ `(&lower + error) * scale = mantissa * fp64_pow2 1023` by (
    qspecl_then [`1023`, `mantissa`] mp_tac fp64_normal_scale
    \\ simp [Abbr `scale`])
  \\ `2 ** 52 <= nearest_even_nat lower error /\
       nearest_even_nat lower error <= 2 ** 53` by (
    qspecl_then [`lower`, `error`] mp_tac nearest_even_nat_bounds
    \\ simp_tac std_ss [EVAL ``(2 : num) ** 52``, EVAL ``(2 : num) ** 53``]
    \\ decide_tac)
  \\ `result =
       (<|Sign := if negative then 1w else 0w;
          Exponent := if nearest_even_nat lower error = 2 ** 53 then 2047w else 2046w;
          Significand := if nearest_even_nat lower error = 2 ** 53
                         then 0w else n2w (nearest_even_nat lower error)|>
        : (52,11) float)` by (
    qunabbrev_tac `scale`
    \\ qspecl_then [`negative`, `lower`, `error`]
         mp_tac normal_float_round_nearest_top_signed
    \\ impl_tac
    >- asm_simp_tac std_ss [EVAL ``(2 : num) ** 52``, EVAL ``(2 : num) ** 53``]
    \\ asm_simp_tac std_ss [LET_THM, Abbr `result`, Abbr `source`])
  \\ `fp64_round_quantize roundTiesToEven negative (1023,mantissa) =
       (F, nearest_even_nat lower error = 2 ** 53,
        error <> 0 \/ nearest_even_nat lower error = 2 ** 53,
        float_to_fp64 result)` by (
    qspecl_then [`negative`, `mantissa`, `lower`, `error`]
         mp_tac fp64_round_quantize_top_nearest_signed
    \\ impl_tac
    >- fs [Abbr `lower`, Abbr `error`,
           EVAL ``(2 : num) ** 52``, EVAL ``(2 : num) ** 53``]
    \\ asm_simp_tac std_ss [Abbr `result`, Abbr `source`])
  \\ `~(abs source < 2 / 2 pow (INT_MAX (:11))) /\
       ~(2 pow (INT_MIN (:11)) <= abs source)` by (
    qspecl_then [`negative`, `1023`, `mantissa`] mp_tac normalized_fp64_source
    \\ asm_simp_tac std_ss
         [LET_THM, Abbr `source`, EVAL ``(1023 : int) < -1022``,
          EVAL ``(1024 : int) <= 1023``])
  \\ Cases_on `nearest_even_nat lower error = 2 ** 53`
  >- (
    RULE_ASSUM_TAC (REWRITE_RULE [EVAL ``(2 : num) ** 53``])
    \\ `float_value result = Infinity` by
      simp [binary_ieeeTheory.float_value_def, EVAL ``(-1w : word11)``]
    \\ qunabbrev_tac `result`
    \\ asm_simp_tac (srw_ss())
         [binary_ieeeTheory.float_round_with_flags_def, LET_THM,
          binary_ieeeTheory.float_is_infinite_def]
    \\ RULE_ASSUM_TAC (REWRITE_RULE
         [EVAL ``words$INT_MAX (:11)``, EVAL ``words$INT_MIN (:11)``])
    \\ asm_simp_tac std_ss [])
  \\ RULE_ASSUM_TAC (REWRITE_RULE
    [EVAL ``(2 : num) ** 52``, EVAL ``(2 : num) ** 53``])
  \\ `0 < scale` by
    simp [Abbr `scale`, realTheory.REAL_LT_DIV, realTheory.REAL_POW_LT]
  \\ `float_value result =
       Float (if negative then -(&(nearest_even_nat lower error) * scale)
              else &(nearest_even_nat lower error) * scale)` by (
    qunabbrev_tac `scale`
    \\ qspecl_then [`negative`, `2046`, `nearest_even_nat lower error`]
         mp_tac normal_rounding_value_signed
    \\ impl_tac >- simp [EVAL ``(2 : num) ** 52``, EVAL ``(2 : num) ** 53``]
    \\ asm_simp_tac std_ss [EVAL ``(2 : num) ** 53``])
  \\ `(float_value result = Float source) <=> error = 0` by (
    qspecl_then [`negative`, `lower`, `error`, `scale`, `result`]
         mp_tac nearest_even_signed_precision
    \\ asm_simp_tac std_ss [Abbr `source`])
  \\ qunabbrev_tac `result`
  \\ asm_simp_tac (srw_ss())
       [binary_ieeeTheory.float_round_with_flags_def, LET_THM,
        binary_ieeeTheory.float_is_infinite_def]
  \\ RULE_ASSUM_TAC (REWRITE_RULE
       [EVAL ``words$INT_MAX (:11)``, EVAL ``words$INT_MIN (:11)``])
  \\ asm_simp_tac std_ss []
QED

Theorem fp64_round_quantize_nearest_flags:
  !negative exponent mantissa.
    1 <= mantissa /\ mantissa < 2 ==>
    fp64_round_quantize roundTiesToEven negative (exponent, mantissa) =
      fp64_nearest_result negative
        (if negative then -(mantissa * fp64_pow2 exponent) else mantissa * fp64_pow2 exponent)
Proof
  qx_genl_tac [`negative`, `exponent`, `mantissa`] \\ strip_tac
  \\ Cases_on `exponent < -1022`
  >- (
    qspecl_then [`negative`, `exponent`, `mantissa`]
         mp_tac fp64_round_quantize_subnormal_nearest_flags
    \\ asm_simp_tac std_ss [])
  \\ Cases_on `exponent < 1023`
  >- (
    `-1022 <= exponent` by intLib.ARITH_TAC
    \\ qspecl_then [`negative`, `exponent`, `mantissa`]
         mp_tac fp64_round_quantize_normal_nearest_flags
    \\ asm_simp_tac std_ss [])
  \\ Cases_on `exponent = 1023`
  >- (
    qspecl_then [`negative`, `mantissa`] mp_tac fp64_round_quantize_top_nearest_flags
    \\ asm_simp_tac std_ss [])
  \\ `1024 <= exponent` by intLib.ARITH_TAC
  \\ qspecl_then [`negative`, `exponent`, `mantissa`]
       mp_tac fp64_round_quantize_large_nearest_flags
  \\ asm_simp_tac std_ss []
QED
