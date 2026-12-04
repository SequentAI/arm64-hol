(* The Armv9.4-A simulation of scalar multiply instructions. *)
Theory aslSimMultiply
Ancestors aslStep arm64Isa integer_word bitstring list arithmetic
Libs aslEvalLib intLib

Theorem i2w_sub[local]:
  (i2w (a - b) : α word) = i2w a - i2w b
Proof
  `a - b = a + (-1) * b : int` by intLib.ARITH_TAC >>
  ASM_REWRITE_TAC[] >>
  REWRITE_TAC[GSYM word_i2w_add, GSYM word_i2w_mul, wordsTheory.word_sub_def,
              i2w_minus_1] >>
  ONCE_REWRITE_TAC[wordsTheory.WORD_NEG_MUL] >>
  REWRITE_TAC[wordsTheory.WORD_MULT_CLAUSES, wordsTheory.WORD_NEG_NEG]
QED

Theorem signed_word32_to64[local]:
  (i2w (w2i (w : word32)) : word64) = sw2sw w
Proof
  mp_tac (Q.SPEC `w2i (w : word32)`
    (INST_TYPE [alpha |-> ``:64``, beta |-> ``:32``] sw2sw_i2w)) >>
  simp[w2i_le, w2i_ge]
QED

Theorem word32_arithmetic[local]:
  ((w2w (x + y : word64) : word32) = w2w x + w2w y) ∧
  ((w2w (x * y) : word32) = w2w x * w2w y)
Proof
  Cases_on `x` using int_word_nchotomy >> Cases_on `y` using int_word_nchotomy >>
  simp[word_i2w_add, word_i2w_mul, w2w_i2w]
QED

Theorem low_bits32[local]:
  (31 -- 0) (x : word64) = w2w (w2w x : word32)
Proof
  blastLib.BBLAST_TAC
QED

Theorem mul_widen[local]:
  dimindex(:α) ≤ dimindex(:β) ⇒
  (n2w (w2n (x : α word) * w2n (y : α word)) : β word) = w2w x * w2w y
Proof
  simp[wordsTheory.word_mul_def, wordsTheory.w2n_w2w]
QED

Theorem asl_sim_mul_add_both[local]:
  asl_sim_both (MulAdd sf sub d n m a)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `sf` >> Cases_on `sub` >> Cases_on `d = 31w` >>
  Cases_on `n = 31w` >> Cases_on `m = 31w` >> Cases_on `a = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[encode_def, flag_field_def, reg_fields_def, insert_field_def, execute_with_def] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (integer_subrange_word :: gpr_def :: lane_def :: aslEvalLib.rel_simps) >>
   rpt strip_tac >> IF_CASES_TAC >> gvs[] >>
   simp[i2w_0, i2w_sub, i2w_pos, GSYM word_i2w_add, GSYM word_i2w_mul,
        GSYM MULT_MINUS_ONE, GSYM wordsTheory.word_mul_def] >>
   REWRITE_TAC[low_bits32, word32_arithmetic, EVAL ``w2w (-1w : word64) : word32``,
               EVAL ``(-1w : word32)``])
QED

Theorem asl_sim_mul_long_both[local]:
  asl_sim_both (MulLong unsigned sub d n m a)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_fetch_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `unsigned` >> Cases_on `sub` >> Cases_on `d = 31w` >>
  Cases_on `n = 31w` >> Cases_on `m = 31w` >> Cases_on `a = 31w` >>~-
  ([`ExecuteA64 _`],
   gvs[encode_def, flag_field_def, reg_fields_def, insert_field_def, execute_with_def] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (gpr_def :: lane_def :: signed_lane_def :: aslEvalLib.rel_simps) >>
   rpt strip_tac >> IF_CASES_TAC >> gvs[] >>
   simp[i2w_0, i2w_sub, i2w_pos, GSYM word_i2w_add, GSYM word_i2w_mul,
        signed_word32_to64, word_0_w2i, GSYM MULT_MINUS_ONE,
        mul_widen])
QED

Theorem signed_word64_to128[local]:
  (i2w (w2i (w : word64)) : word128) = sw2sw w
Proof
  mp_tac (Q.SPEC `w2i (w : word64)`
    (INST_TYPE [alpha |-> ``:128``, beta |-> ``:64``] sw2sw_i2w)) >>
  simp[w2i_le, w2i_ge]
QED

Theorem mul_high_bits[local]:
  ((127 >< 64) (x : word128) : word64) = w2w (x >>> 64)
Proof
  blastLib.BBLAST_TAC
QED

Theorem asl_sim_mul_high_both[local]:
  asl_sim_both (MulHigh signed d n m)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `signed` >> Cases_on `d = 31w` >> Cases_on `n = 31w` >> Cases_on `m = 31w` >>~-
  ([`DecodeA64 _ _`],
   gvs[encode_def, flag_field_def, reg_fields_def, insert_field_def, execute_with_def] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC aslEvalLib.FIELDS_CONV >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (gpr_def :: mul_high_bits :: aslEvalLib.rel_simps) >>
   rpt strip_tac >> IF_CASES_TAC >>
   gvs[i2w_0, i2w_pos, word_0_w2i, GSYM word_i2w_mul, signed_word64_to128, mul_widen])
QED

Theorem asl_sim_multiply_cases_both:
  asl_sim_both (MulAdd sf sub d n m a) ∧ asl_sim_both (MulLong unsigned sub d n m a) ∧
  asl_sim_both (MulHigh signed d n m)
Proof
  simp[asl_sim_mul_add_both, asl_sim_mul_long_both, asl_sim_mul_high_both]
QED

Theorem asl_sim_multiply_cases = aslEvalLib.pilot_simulation asl_sim_multiply_cases_both
