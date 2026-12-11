Theory arm64Fp
Ancestors machine_ieee binary_ieee binary64Arith binary64Flags binary64 binaryFloatGrid integer_word words
Libs cv_transLib wordsLib

Datatype:
  arm_fp_unary = FmovD | Fabs | Fneg | Fsqrt
End

Datatype:
  arm_fp_binary = Fadd | Fsub | Fmul | Fdiv
End

Datatype:
  arm_fp_result = <| value : 'a; exceptions : word64; force_ufc : bool |>
End

Definition fp_result_def:
  fp_result value exceptions = <| value := value; exceptions := exceptions; force_ufc := F |>
End

Definition fp_flush_result_def:
  fp_flush_result value exceptions =
    (fp_result value exceptions) with force_ufc := T
End

Definition fp_rounding_def:
  fp_rounding (fpcr:word64) =
    if word_bit 23 fpcr then
      if word_bit 22 fpcr then roundTowardZero else roundTowardNegative
    else if word_bit 22 fpcr then roundTowardPositive
    else roundTiesToEven
End

Definition fp_status_def:
  fp_status (fpcr:word64) (fpsr:word64) result =
    if ((fpcr >>> 8) && result.exceptions) ≠ 0w then NONE
    else SOME (fpsr || result.exceptions || if result.force_ufc then 8w else 0w)
End

Definition fp_merge64_def:
  fp_merge64 (fpcr:word64) (merge:word128) (value:word64) : word128 =
    (if word_bit 2 fpcr then merge && 0xffffffffffffffff0000000000000000w
     else 0w) || w2w value
End

Definition fp_default_nan_def:
  fp_default_nan (fpcr:word64) = f64_with_sign (word_bit 1 fpcr) f64_nan
End

Definition fp_nan_result_def:
  fp_nan_result fpcr a b =
    let asn = f64_is_signalling a; bsn = f64_is_signalling b;
        selected =
          if word_bit 1 fpcr ∧ f64_is_nan a ∧ f64_is_nan b then a
          else if asn then a
          else if bsn then b
          else if f64_is_nan a then a else b
    in
      fp_result
        (if word_bit 25 fpcr then fp_default_nan fpcr
         else selected || 0x0008000000000000w)
        (if asn ∨ bsn then 1w else 0w)
End

Definition fp_unpack_def:
  fp_unpack (fpcr:word64) w =
    let legacy_flush = (word_bit 24 fpcr ∧ ¬word_bit 1 fpcr) in
    if f64_is_subnormal w ∧ (legacy_flush ∨ word_bit 0 fpcr) then
      (f64_with_sign (f64_sign w) 0w, if legacy_flush then 128w else 0w : word64)
    else (w, 0w)
End

Definition fp_denorm_def:
  fp_denorm (fpcr:word64) a b : word64 =
    if word_bit 1 fpcr ∧ (f64_is_subnormal a ∨ f64_is_subnormal b) then 128w else 0w
End

Definition fp_round_exceptions_def:
  fp_round_exceptions ieee : word64 =
    (if ieee.Overflow then 4w else 0w) ||
    (if ieee.Precision then 16w else 0w)
End

Definition fp_arith_round_def:
  fp_arith_round (fpcr:word64) n d (ieee, w:word64) =
    let alt = word_bit 1 fpcr;
        tiny = (n ≠ 0 ∧
          (if alt then f64_tiny (fp_rounding fpcr) (f64_sign w) n d
           else n < 2 ** 52 * d))
    in
      if tiny ∧ word_bit 24 fpcr then
        fp_flush_result (f64_with_sign (f64_sign w) 0w) (if alt then 16w else 0w)
      else fp_result w (fp_round_exceptions ieee ||
        if tiny ∧ (ieee.Precision ∨ word_bit 11 fpcr) then 8w else 0w)
End

Definition fp_add_values_def:
  fp_add_values fpcr a b =
    if f64_is_inf a ∧ f64_is_inf b ∧ f64_sign a ≠ f64_sign b then
      fp_result (fp_default_nan fpcr) 1w
    else if f64_is_inf a then fp_result a 0w
    else if f64_is_inf b then fp_result b 0w
    else fp_arith_round fpcr (Num (ABS (f64_signed_units a + f64_signed_units b))) 1
      (f64_add_finite (fp_rounding fpcr) a b)
End

Definition fp_mul_values_def:
  fp_mul_values fpcr a b =
    let negative = (f64_sign a ≠ f64_sign b);
        inf = (f64_is_inf a ∨ f64_is_inf b);
        zero = (f64_is_zero a ∨ f64_is_zero b)
    in
      if inf ∧ zero then fp_result (fp_default_nan fpcr) 1w
      else if inf then fp_result (f64_with_sign negative f64_inf) 0w
      else if zero then fp_result (f64_with_sign negative 0w) 0w
      else
        let numerator = f64_units a * f64_units b; denominator = 2 ** 1074 in
        fp_arith_round fpcr numerator denominator
          (f64_round_flags (fp_rounding fpcr) negative numerator denominator)
End

Definition fp_div_values_def:
  fp_div_values fpcr a b =
    let negative = (f64_sign a ≠ f64_sign b);
        ai = f64_is_inf a; bi = f64_is_inf b;
        az = f64_is_zero a; bz = f64_is_zero b
    in
      if (ai ∧ bi) ∨ (az ∧ bz) then fp_result (fp_default_nan fpcr) 1w
      else if ai ∨ bz then fp_result (f64_with_sign negative f64_inf)
        (if ai then 0w else 2w)
      else if az ∨ bi then fp_result (f64_with_sign negative 0w) 0w
      else
        let numerator = f64_units a * 2 ** 1074; denominator = f64_units b in
        fp_arith_round fpcr numerator denominator
          (f64_round_flags (fp_rounding fpcr) negative numerator denominator)
End

Definition fp_binary_def:
  fp_binary fpcr op x y =
    let (a, ax) = fp_unpack fpcr x;
        (b, bx) = fp_unpack fpcr y;
        (result, denorm) =
          if f64_is_nan a ∨ f64_is_nan b then (fp_nan_result fpcr a b, 0w)
          else
            let result =
              case op of
                Fadd => fp_add_values fpcr a b
              | Fsub => fp_add_values fpcr a (f64_with_sign (¬f64_sign b) b)
              | Fmul => fp_mul_values fpcr a b
              | Fdiv => fp_div_values fpcr a b
            in (result, if op = Fdiv ∧ f64_is_zero b then 0w else fp_denorm fpcr a b)
    in result with exceptions := result.exceptions || ax || bx || denorm
End

Definition fp_sqrt_def:
  fp_sqrt fpcr w =
    let (x, denorm) = fp_unpack fpcr w;
        result =
          if f64_is_nan x then fp_nan_result fpcr x x
          else if f64_is_zero x then fp_result x 0w
          else if f64_sign x then fp_result (fp_default_nan fpcr) 1w
          else if f64_is_inf x then fp_result x 0w
          else let (ieee, value) = f64_sqrt_positive (fp_rounding fpcr) x in
            fp_result value (fp_round_exceptions ieee || fp_denorm fpcr x x)
    in result with exceptions := result.exceptions || denorm
End

Definition fp_unary_def:
  fp_unary fpcr op w =
    case op of
      FmovD => fp_result w 0w
    | Fsqrt => fp_sqrt fpcr w
    | _ =>
      fp_result (if word_bit 1 fpcr ∧ f64_is_nan w then w else
        f64_with_sign (op = Fneg ∧ ¬f64_sign w) w) 0w
End

Definition fp64_compare_bits_def:
  fp64_compare_bits a b = float_compare (fp64_to_float a) (fp64_to_float b)
End

Definition fp_compare_def:
  fp_compare fpcr signal_all x y =
    let (a, ax) = fp_unpack fpcr x; (b, bx) = fp_unpack fpcr y;
        order = fp64_compare_bits a b
    in fp_result
      (case order of LT => (T,F,F,F) | EQ => (F,T,T,F) |
                     GT => (F,F,T,F) | UN => (F,F,T,T))
      (ax || bx ||
       if order = UN then
         (if signal_all ∨ f64_is_signalling a ∨ f64_is_signalling b then 1w else 0w)
       else fp_denorm fpcr a b)
End

Definition fp_from_gpr_def:
  fp_from_gpr fpcr sf unsigned (x:word64) =
    let intval =
      if sf then (if unsigned then &(w2n x) else w2i x)
      else let w = w2w x : word32 in (if unsigned then &(w2n w) else w2i w);
        (ieee, value) = f64_from_int (fp_rounding fpcr) intval
    in fp_result value (fp_round_exceptions ieee)
End

Definition fp_to_gpr_def:
  fp_to_gpr fpcr sf w =
    let (x, denorm) = fp_unpack fpcr w;
        (lo:int, hi:int) = if sf then (-9223372036854775808,9223372036854775807)
                          else (-2147483648,2147483647);
        (value, raised) =
          case f64_to_int roundTiesToEven x of
            NONE => (if f64_is_nan x then 0 else if f64_sign x then lo else hi, 1w)
          | SOME (i, inexact) =>
            if i < lo then (lo, 1w)
            else if hi < i then (hi, 1w)
            else (i, if inexact then 16w else 0w)
    in fp_result (if sf then i2w value else w2w (i2w value : word32) : word64)
         (raised || denorm)
End

val () = cv_auto_trans
  (SIMP_RULE (srw_ss()) [fp_compare_bits, fp_real_lt_def, fp_magnitude_lt_def,
     fp_is_nan_bits, fp_is_infinite_bits, fp_is_zero_bits, fp64_to_float_def,
     float_component_equality, word_L_def, word_T_def, INT_MIN_def, UINT_MAX_def]
    fp64_compare_bits_def);

val () = List.app cv_auto_trans
  [fp_result_def, fp_flush_result_def, fp_rounding_def, fp_status_def, fp_merge64_def,
   fp_default_nan_def, fp_nan_result_def, fp_unpack_def, fp_denorm_def,
   fp_round_exceptions_def, fp_arith_round_def, fp_add_values_def, fp_mul_values_def,
   fp_div_values_def, fp_binary_def, fp_sqrt_def, fp_unary_def, fp_compare_def,
   fp_from_gpr_def, fp_to_gpr_def];
