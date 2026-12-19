Theory aslSimSimdThreeSameShift
Ancestors aslLemmas aslMemLemmas aslSimCryptoLemmas aslSimSimdArith aslSimSimdLanes
          aslSimSimdVec arm64Asl arm64Isa arm64Simd
Libs aslSimCryptoLib aslSimSimdLib aslSimSimdThreeSameLib wordsLib intLib

open aslSimSimdLib aslSimSimdThreeSameLib

val (DECODE_TAC, EXPAND_EXECUTE_TAC) = execution_tactics
  [armv9_p31Theory.execute_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd_def]

Theorem signed_register_shift[local]:
  (if 0 ≤ (shift:int) then returnS (shl_int_general x shift)
   else RShr x (-shift) rounding) =
  returnS (if 0 ≤ shift then x * &(2 ** Num shift)
           else rshr rounding x (Num (-shift)))
Proof
  REWRITE_TAC [integerTheory.int_ge] >>
  Cases_on `0 ≤ shift` >>
  asm_rewrite_tac [] >-
    (`&(Num shift) = shift` by simp[] >>
     mp_tac (Q.INST [`n` |-> `Num shift`, `v` |-> `x`] simd_shl_int_general) >>
     asm_rewrite_tac [] >> disch_then SUBST1_TAC >> REFL_TAC) >>
  `&(Num (-shift)) = -shift` by (simp[] >> intLib.ARITH_TAC) >>
  `0 < Num (-shift)` by
    (PURE_REWRITE_TAC [GSYM integerTheory.INT_LT] >>
     asm_rewrite_tac [] >> intLib.ARITH_TAC) >>
  mp_tac (Q.INST [`n` |-> `Num (-shift)`, `v` |-> `x`,
                  `do_round` |-> `rounding`] simd_rshr) >>
  asm_rewrite_tac [] >> disch_then ACCEPT_TAC
QED

Theorem low_byte_extract[local]:
  dimindex(:α) ≥ 8 ⇒ ((7 >< 0) (v:α word):word8) = w2w v
Proof
  strip_tac >>
  REWRITE_TAC [wordsTheory.WORD_w2w_EXTRACT] >>
  Cases_on `dimindex(:α) = 8` >> simp[] >>
  `8 < dimindex(:α) ∧ 8 ≤ dimindex(:α) - 1` by decide_tac >>
  asm_simp_tac (srw_ss() ++ wordsLib.SIZES_ss) [wordsTheory.WORD_EXTRACT_MIN_HIGH]
QED

val byte_rules = map (at_width low_byte_extract) lane_widths

Theorem shift_narrow_cast[local]:
  dimindex(:β) ≤ 64 ⇒
  (w2w (w2w (v:α word):word64):β word) = w2w v
Proof
  simp[GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >>
  rpt strip_tac >>
  `x < 64` by decide_tac >>
  asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss) [wordsTheory.w2w]
QED

val low_lane_casts = map (fn w =>
  at_widths wordsTheory.WORD_w2w_EXTRACT (128, w)
  |> SIMP_RULE numeric_ss [wordsTheory.WORD_EXTRACT_MIN_HIGH]) lane_widths

Theorem shift_qc_bind[local]:
  bindS (if sat then bindS (read_regS FPSR_ref)
    (λx. bindS (read_regS FPSR_ref)
      (λy. write_regS FPSR_ref
        (x with FPSR_Type_bits := update_subrange_vec_dec y.FPSR_Type_bits 27 27 (1w:word1))))
    else returnS ()) next =
  λasl. next () (simd_update_qc sat asl)
Proof
  simp[FUN_EQ_THM, sail2_state_monadTheory.bindS_def, simd_update_qc_eval]
QED

Theorem shift_return_state_bind[local]:
  bindS (λasl. returnS x (update asl)) next = λasl. next x (update asl)
Proof
  simp[FUN_EQ_THM, sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def]
QED

Theorem three_same_shift:
  opc = 8w ∨ opc = 9w ∨ opc = 10w ∨ opc = 11w ⇒
  asl_sim_both (SimdThreeSame scalar q u sz opc d n m)
Proof
  DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
  CASES_TAC >>
  (ALL_TAC >-
   (START_TAC >>
    fs[three_same_ok_def, LET_THM] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC (signed_register_shift :: byte_rules) >>
    simp_tac bool_ss [shift_qc_bind, shift_return_state_bind] >>
    READ_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    EXPAND_VALUE_TAC [] >>
    LANE_VALUE_TAC >>
    FINISH_VALUE_TAC (shift_elem_def :: saturate_def :: LET_THM :: lane_ints @ byte_rules @
      [aslMemLemmasTheory.w2w_w2w_wide, wordsTheory.w2w_id]) >>
    FINISH_VALUE_TAC (shift_narrow_cast :: low_lane_casts @
      [wordsTheory.WORD_EXTRACT_COMP_THM, arithmeticTheory.MIN_DEF])))
QED
