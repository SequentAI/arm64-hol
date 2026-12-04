(* The Armv9.4-A simulation of scalar bit operations. *)
Theory aslSimBitOp
Ancestors aslStep aslLemmas arm64Isa arm64Simd
Libs aslEvalLib

Theorem leading_zeros_bound[local]:
  leading_zeros k x ≤ k
Proof
  Induct_on `k` >> simp[leading_zeros_def] >> TRY IF_CASES_TAC >> simp[]
QED

Theorem leading_zeros_low32:
  k ≤ 32 ⇒ leading_zeros k (w2w (w2w (x : word64) : word32)) = leading_zeros k x
Proof
  Induct_on `k` >> simp[leading_zeros_def] >> strip_tac >>
  `k < 32 ∧ k < 64` by decide_tac >>
  `word_bit k (w2w (w2w x : word32) : word64) = word_bit k x`
    by (asm_simp_tac (srw_ss() ++ wordsLib.SIZES_ss) [wordsTheory.word_bit_def, wordsTheory.w2w]) >>
  Cases_on `word_bit k x` >> gvs[]
QED

Theorem count_result32:
  k ≤ 32 ⇒
  (w2w (n2w (leading_zeros k (x : word64)) : word32) : word64) =
  n2w (leading_zeros k x)
Proof
  strip_tac >>
  `leading_zeros k x ≤ 32` by metis_tac[leading_zeros_bound, arithmeticTheory.LESS_EQ_TRANS] >>
  `leading_zeros k x < dimword(:32)` by
    (irule arithmeticTheory.LESS_EQ_LESS_TRANS >> qexists_tac `32` >>
     simp[leading_zeros_bound, EVAL ``dimword(:32)``]) >>
  gvs[wordsTheory.w2w_def, wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD]
QED

Theorem leading_sign_low32[local]:
  k ≤ 31 ⇒
  leading_zeros k (w2w ((w2w (x : word64) : word32) ?? (w2w x : word32) >>> 1)) =
  leading_zeros k (x ?? x >>> 1)
Proof
  Induct_on `k` >> simp[leading_zeros_def] >> strip_tac >>
  `k ≤ 31 ∧ k < dimindex(:32) ∧ k < dimindex(:64) ∧
    k + 1 < dimindex(:32) ∧ k + 1 < dimindex(:64)`
    by (simp[] >> decide_tac) >>
  `word_bit k (w2w ((w2w x : word32) ?? (w2w x : word32) >>> 1) : word64) =
    word_bit k (x ?? x >>> 1)`
    by (asm_simp_tac (srw_ss() ++ wordsLib.SIZES_ss ++ fcpLib.FCP_ss)
          [wordsTheory.word_bit_def, wordsTheory.w2w, wordsTheory.word_xor_def,
           wordsTheory.word_lsr_def] >>
        `k + 1 < 32 ∧ k + 1 < 64` by (fs[] >> decide_tac) >> simp[]) >>
  simp[]
QED

Theorem asl_sim_count_both[local]:
  (op = Clz ∨ op = Cls) ⇒ asl_sim_both (BitOp sf op d n)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `sf` >> Cases_on `d = 31w` >> Cases_on `n = 31w` >>~-
  ([`DecodeA64 _ _`],
   gvs[encode_def, bit_op_base_def, flag_field_def, reg_fields_def, insert_field_def,
       execute_with_def] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   irule_at (Pos hd) EQ_REFL >>
   simp[gpr_def, bit_op_value_def, lane_size_def] >>
   fs aslEvalLib.rel_simps >>
   simp[count_result32, leading_zeros_low32, leading_sign_low32, integer_wordTheory.i2w_pos,
        wordsTheory.WORD_XOR_CLAUSES, wordsTheory.ZERO_SHIFT])
QED

Theorem asl_sim_reverse_bytes_both[local]:
  (op = Rev ∨ op = Rev16 ∨ op = Rev32) ⇒ asl_sim_both (BitOp sf op d n)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `sf` >> Cases_on `d = 31w` >> Cases_on `n = 31w` >>~-
  ([`DecodeA64 _ _`],
   gvs[encode_def, bit_op_base_def, flag_field_def, reg_fields_def, insert_field_def,
       execute_with_def] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (gpr_def :: bit_op_value_def :: lane_size_def :: aslEvalLib.rel_simps) >>
   simp[numLib.SUC_RULE reverse_bytes_def, numLib.SUC_RULE reverse_groups_def] >>
   rpt strip_tac >> TRY IF_CASES_TAC >> simp[] >> blastLib.BBLAST_TAC)
QED

Theorem bit_reverse_bound[local]:
  BIT_REVERSE k x < 2 ** k
Proof
  Induct_on `k` >> simp[bitTheory.BIT_REVERSE_def, arithmeticTheory.EXP] >>
  Cases_on `BIT k x` >> fs[bitTheory.SBIT_def] >> decide_tac
QED

Theorem reverse_result32:
  (w2w (word_reverse (w2w (x : word64) : word32)) : word64) =
  n2w (BIT_REVERSE 32 (w2n x))
Proof
  `BIT_REVERSE 32 (w2n x) < dimword(:32)` by
    (REWRITE_TAC[wordsTheory.dimword_def, EVAL ``dimindex(:32)``] >>
     MATCH_ACCEPT_TAC bit_reverse_bound) >>
  gvs[wordsTheory.w2w_def, wordsTheory.word_reverse_n2w, wordsTheory.w2n_n2w,
      arithmeticTheory.LESS_MOD]
QED

Theorem bit_reverse_zero[local]:
  BIT_REVERSE k 0 = 0
Proof
  Induct_on `k` >> simp[bitTheory.BIT_REVERSE_def, bitTheory.SBIT_def]
QED

Theorem reverse_result64 =
  GSYM (SIMP_RULE (srw_ss()) []
    (Q.SPEC `w2n (w : word64)` (INST_TYPE [alpha |-> ``:64``] wordsTheory.word_reverse_n2w)))

Theorem asl_sim_rbit_both[local]:
  asl_sim_both (BitOp sf Rbit d n)
Proof
  rewrite_tac[asl_sim_both_def, asl_sim_def, asl_sim_full_def] >> rpt strip_tac >>
  FIRST [drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode,
         drule_then (drule_then (drule_then ho_match_mp_tac)) asl_next_decode_full] >>
  imp_res_tac state_rel_gpr >>
  Cases_on `sf` >> Cases_on `d = 31w` >> Cases_on `n = 31w` >>~-
  ([`DecodeA64 _ _`],
   gvs[encode_def, bit_op_base_def, flag_field_def, reg_fields_def, insert_field_def,
       execute_with_def] >>
   TRY (qpat_x_assum `_ = fetch _ _` (assume_tac o SYM)) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   CONV_TAC (aslEvalLib.FIELDS_CONV THENC aslEvalLib.LITERAL_FIELDS_CONV) >>
   aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >> aslEvalLib.EXEC_STEP_TAC >>
   irule_at (Pos hd) EQ_REFL >>
   gvs (gpr_def :: bit_op_value_def :: lane_size_def :: aslEvalLib.rel_simps) >>
   simp[reverse_result32, reverse_result64, bit_reverse_zero, wordsTheory.word_reverse_0])
QED

Theorem asl_sim_bit_op_both:
  asl_sim_both (BitOp sf op d n)
Proof
  Cases_on `op` >> simp[asl_sim_count_both, asl_sim_reverse_bytes_both, asl_sim_rbit_both]
QED

Theorem asl_sim_bit_op = aslEvalLib.pilot_simulation asl_sim_bit_op_both
