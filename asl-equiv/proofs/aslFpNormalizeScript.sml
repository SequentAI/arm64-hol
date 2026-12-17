Theory aslFpNormalize
Ancestors aslFpUnpack lem_num intreal sail2_valuesAuxiliary
Libs intLib

val _ = Parse.temp_remove_ovl_mapping "mantissa"
  {Name = "mantissa", Thy = "binary_ieeeProps"}

Triviality normalize_halving:
  !n (exponent : int) (mantissa : real).
    1 <= mantissa /\ mantissa < 2 ==>
    sail2_values$while (exponent, mantissa * 2 pow n)
      (\(e, m). 2 <= m) (\(e, m). (e + 1, m / 2)) =
    (exponent + &n, mantissa)
Proof
  Induct
  >- (
    qx_genl_tac [`exponent`, `mantissa`]
    \\ strip_tac
    \\ simp [realTheory.pow, Once sail2_valuesAuxiliaryTheory.while_rw,
             GSYM realTheory.REAL_NOT_LT])
  \\ qx_genl_tac [`exponent`, `mantissa`]
  \\ strip_tac
  \\ `1 <= (2 : real) pow n` by simp [realTheory.REAL_POW_LE_1]
  \\ `1 <= mantissa * 2 pow n` by (
    qspecl_then [`1`, `mantissa`, `1`, `2 pow n`] mp_tac realTheory.REAL_LE_MUL2
    \\ simp [])
  \\ `2 <= mantissa * 2 pow SUC n` by (
    simp [realTheory.pow]
    \\ qpat_x_assum `1 <= mantissa * 2 pow n` mp_tac
    \\ RealField.REAL_ARITH_TAC)
  \\ simp [Once sail2_valuesAuxiliaryTheory.while_rw]
  \\ `mantissa * 2 pow SUC n / 2 = mantissa * 2 pow n` by (
    simp [realTheory.pow]
    \\ RealField.REAL_ARITH_TAC)
  \\ simp [integerTheory.INT, integerTheory.INT_ADD_ASSOC,
           integerTheory.INT_ADD_COMM]
QED

Triviality normalize_doubling:
  !n (exponent : int) (mantissa : real).
    1 <= mantissa /\ mantissa < 2 ==>
    sail2_values$while (exponent, mantissa / 2 pow n)
      (\(e, m). m < 1) (\(e, m). (e - 1, m * 2)) =
    (exponent - &n, mantissa)
Proof
  Induct
  >- (
    qx_genl_tac [`exponent`, `mantissa`]
    \\ strip_tac
    \\ simp [realTheory.pow, Once sail2_valuesAuxiliaryTheory.while_rw,
             GSYM realTheory.REAL_NOT_LE])
  \\ qx_genl_tac [`exponent`, `mantissa`]
  \\ strip_tac
  \\ `1 <= (2 : real) pow n` by simp [realTheory.REAL_POW_LE_1]
  \\ `0 < (2 : real) pow SUC n` by simp [realTheory.REAL_POW_LT]
  \\ `2 <= (2 : real) pow SUC n` by (
    simp [realTheory.pow]
    \\ qpat_x_assum `1 <= (2 : real) pow n` mp_tac
    \\ RealField.REAL_ARITH_TAC)
  \\ `mantissa / 2 pow SUC n < 1` by (
    simp [realTheory.REAL_LT_LDIV_EQ]
    \\ irule realTheory.REAL_LTE_TRANS
    \\ qexists_tac `2`
    \\ simp [])
  \\ simp [Once sail2_valuesAuxiliaryTheory.while_rw]
  \\ `mantissa / 2 pow SUC n * 2 = mantissa / 2 pow n` by (
    simp [realTheory.pow]
    \\ RealField.REAL_FIELD_TAC)
  \\ full_simp_tac std_ss
       [realTheory.REAL_MUL_COMM, realTheory.real_div,
        integerTheory.INT, integerTheory.INT_SUB, integerTheory.INT_ADD_ASSOC,
        integerTheory.INT_ADD_COMM]
  \\ intLib.ARITH_TAC
QED

Triviality normalized_large_exists:
  !magnitude : real.
    1 <= magnitude ==>
    ?n mantissa. 1 <= mantissa /\ mantissa < 2 /\
                 magnitude = mantissa * 2 pow n
Proof
  qx_gen_tac `magnitude`
  \\ strip_tac
  \\ qspec_then `\n:num. (magnitude : real) < 2 pow n`
    (fn th => qspec_then `magnitude : real`
      (strip_assume_tac o MP (BETA_RULE th)) realTheory.REAL_ARCH_POW2)
    WhileTheory.LEAST_EXISTS_IMP
  \\ qabbrev_tac `least_power = LEAST n. magnitude < 2 pow n`
  \\ namedCases_on `least_power` ["", "power"]
  >- (
    fs [realTheory.pow]
    \\ RealField.REAL_ASM_ARITH_TAC)
  \\ `2 pow power <= magnitude` by (
    qpat_assum `!n. n < SUC power ==> _` (qspec_then `power` mp_tac)
    \\ simp [GSYM realTheory.REAL_NOT_LT])
  \\ `0 < (2 : real) pow power` by simp [realTheory.REAL_POW_LT]
  \\ `(2 : real) pow power <> 0` by simp [realTheory.POW_NZ]
  \\ qexistsl_tac [`power`, `magnitude / 2 pow power`]
  \\ asm_simp_tac std_ss
       [realTheory.REAL_LE_RDIV_EQ, realTheory.REAL_LT_LDIV_EQ,
        realTheory.REAL_MUL_LID, realTheory.REAL_DIV_RMUL]
  \\ fs [realTheory.pow]
QED

Triviality normalized_small_exists:
  !magnitude : real.
    0 < magnitude /\ magnitude < 1 ==>
    ?n mantissa. 1 <= mantissa /\ mantissa < 2 /\
                 magnitude = mantissa / 2 pow n
Proof
  qx_gen_tac `magnitude`
  \\ strip_tac
  \\ qspec_then `inv (magnitude : real)`
       (qx_choose_then `bound` assume_tac) realTheory.REAL_ARCH_POW2
  \\ Q.SUBGOAL_THEN `?n. 1 <= magnitude * 2 pow n` ASSUME_TAC
  >- (
    qexists_tac `bound`
    \\ fs [realTheory.REAL_INV_1OVER, realTheory.REAL_LT_LDIV_EQ]
    \\ qpat_x_assum `1 / magnitude < _` mp_tac
    \\ asm_simp_tac std_ss [realTheory.REAL_LT_LDIV_EQ]
    \\ RealField.REAL_ARITH_TAC)
  \\ qspec_then `\n:num. 1 <= (magnitude : real) * 2 pow n`
       (mp_tac o BETA_RULE) WhileTheory.LEAST_EXISTS_IMP
  \\ asm_simp_tac std_ss []
  \\ qabbrev_tac `least_power = LEAST n. 1 <= magnitude * 2 pow n`
  \\ strip_tac
  \\ namedCases_on `least_power` ["", "power"]
  >- (
    fs [realTheory.pow]
    \\ RealField.REAL_ASM_ARITH_TAC)
  \\ `magnitude * 2 pow power < 1` by (
    qpat_assum `!n. n < SUC power ==> _` (qspec_then `power` mp_tac)
    \\ simp [GSYM realTheory.REAL_NOT_LE])
  \\ `magnitude * 2 pow SUC power < 2` by (
    simp_tac std_ss [realTheory.pow]
    \\ qpat_assum `magnitude * 2 pow power < 1` mp_tac
    \\ RealField.REAL_ARITH_TAC)
  \\ `0 < (2 : real) pow SUC power` by simp [realTheory.REAL_POW_LT]
  \\ qexistsl_tac [`SUC power`, `magnitude * 2 pow SUC power`]
  \\ asm_simp_tac std_ss [realTheory.REAL_EQ_RDIV_EQ]
QED

Theorem FPRound_normalize:
  !magnitude : real.
    0 < magnitude ==>
    ∀exponent mantissa.
    sail2_values$while
      (sail2_values$while (0 : int, magnitude)
        (λ(e, m). m < 1) (λ(e, m). (e - 1, m * 2)))
      (λ(e, m). 2 ≤ m) (λ(e, m). (e + 1, m / 2)) =
      (exponent, mantissa) ⇒
    1 ≤ mantissa ∧ mantissa < 2 ∧ magnitude = mantissa * realPowInteger 2 exponent
Proof
  qx_gen_tac `magnitude`
  \\ strip_tac
  \\ Cases_on `magnitude < 1`
  >- (
    qspec_then `magnitude` mp_tac normalized_small_exists
    \\ impl_tac >- simp []
    \\ disch_then (qx_choosel_then [`power`, `mantissa`] strip_assume_tac)
    \\ `sail2_values$while (0 : int, magnitude)
         (\(e, m). m < 1) (\(e, m). (e - 1, m * 2)) =
         (-&power, mantissa)` by (
      qspecl_then [`power`, `0`, `mantissa`] mp_tac normalize_doubling
      \\ simp [])
    \\ `sail2_values$while (-&power : int, mantissa)
         (\(e, m). 2 <= m) (\(e, m). (e + 1, m / 2)) =
         (-&power, mantissa)` by
      simp [Once sail2_valuesAuxiliaryTheory.while_rw, GSYM realTheory.REAL_NOT_LT]
    \\ asm_simp_tac std_ss
         [LET_THM, pairTheory.FST, pairTheory.SND,
          realPowInteger_neg_of_num, GSYM realTheory.real_div] >>
    rpt strip_tac >> gvs[GSYM realTheory.real_div])
  \\ `sail2_values$while (0 : int, magnitude)
     (\(e, m). m < 1) (\(e, m). (e - 1, m * 2)) =
     (0, magnitude)` by simp [Once sail2_valuesAuxiliaryTheory.while_rw]
  \\ `1 <= magnitude` by fs [GSYM realTheory.REAL_NOT_LT]
  \\ qspec_then `magnitude` mp_tac normalized_large_exists
  \\ simp []
  \\ disch_then (qx_choosel_then [`power`, `mantissa`] strip_assume_tac)
  \\ full_simp_tac std_ss
       [LET_THM, pairTheory.FST, pairTheory.SND, normalize_halving,
        integerTheory.INT_ADD_LID, realPowInteger_of_num] >>
  rpt strip_tac >> gvs[]
QED

