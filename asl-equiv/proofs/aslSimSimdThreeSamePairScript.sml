Theory aslSimSimdThreeSamePair
Ancestors aslLemmas aslMemLemmas aslSimCryptoLemmas aslSimSimdArith aslSimSimdLanes
          aslSimSimdVec arm64Asl arm64Isa arm64Simd
Libs aslSimCryptoLib aslSimSimdLib aslSimSimdThreeSameLib wordsLib

open aslSimSimdLib aslSimSimdThreeSameLib

val (DECODE_TAC, EXPAND_EXECUTE_TAC) = execution_tactics
  [armv9_p30Theory.execute_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair_def,
   armv9_p25Theory.execute_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair_def]

Theorem pair_extract_low[local]:
  FINITE univ(:α) ∧ dimindex(:β) = 2 * dimindex(:α) ∧
  hi < dimindex(:α) ⇒
  ((hi >< lo) (((v:α word) @@ (w:α word)):β word):γ word) = (hi >< lo) w
Proof
  strip_tac >>
  `((dimindex(:α) - 1 >< 0) ((v @@ w):β word):α word) = w` by
    (irule (CONJUNCT1 (UNDISCH (SPEC_ALL wordsTheory.EXTRACT_CONCAT))
      |> DISCH_ALL) >> simp[]) >>
  `MIN (dimindex(:α) - 1) (MIN hi (MIN (dimindex(:β) - 1) (dimindex(:α) - 1))) = hi`
    by (simp[arithmeticTheory.MIN_DEF] >> decide_tac) >>
  qpat_x_assum `(( _ >< _) _ : α word) = w`
    (mp_tac o AP_TERM ``(hi >< lo):α word -> γ word``) >>
  simp_tac (bool_ss ++ numSimps.REDUCE_ss)
    [wordsTheory.WORD_EXTRACT_COMP_THM, arithmeticTheory.ADD_0] >>
  qpat_x_assum `dimindex(:β) = _` (K ALL_TAC) >>
  asm_rewrite_tac []
QED

Theorem pair_extract_high[local]:
  FINITE univ(:α) ∧ dimindex(:β) = 2 * dimindex(:α) ∧
  dimindex(:α) ≤ lo ∧ lo ≤ hi ∧ hi < dimindex(:β) ⇒
  ((hi >< lo) (((v:α word) @@ (w:α word)):β word):γ word) =
  ((hi - dimindex(:α)) >< (lo - dimindex(:α))) v
Proof
  strip_tac >>
  `((dimindex(:α) + dimindex(:α) - 1 >< dimindex(:α)) ((v @@ w):β word):α word) = v` by
    (irule (CONJUNCT2 (UNDISCH (SPEC_ALL wordsTheory.EXTRACT_CONCAT))
      |> DISCH_ALL) >> simp[]) >>
  `hi - dimindex(:α) + dimindex(:α) = hi ∧
   lo - dimindex(:α) + dimindex(:α) = lo` by decide_tac >>
  `MIN (dimindex(:α) + dimindex(:α) - 1)
      (MIN hi (MIN (dimindex(:β) - 1) (dimindex(:α) + dimindex(:α) - 1))) = hi`
    by (simp[arithmeticTheory.MIN_DEF] >> decide_tac) >>
  qpat_x_assum `(( _ >< _) _ : α word) = v`
    (mp_tac o AP_TERM ``((hi - dimindex(:α)) >< (lo - dimindex(:α))):α word -> γ word``) >>
  simp_tac (bool_ss ++ numSimps.REDUCE_ss) [wordsTheory.WORD_EXTRACT_COMP_THM] >>
  qpat_x_assum `dimindex(:β) = _` (K ALL_TAC) >>
  asm_rewrite_tac []
QED

val pair_rules =
  map (fn w => at_widths simd_elem_read (w, 256)) lane_widths @
  List.concat (map (fn w =>
    map (fn th => at_widths th (w, 2 * w)) [pair_extract_low, pair_extract_high])
    [64,128]) @
  [sail2_operators_mwordsTheory.concat_vec_def]

val pair_value_rules =
  min_max_rules @ narrow_arithmetic_rules @
  [aslMemLemmasTheory.w2w_w2w_wide]

Theorem three_same_pairwise:
  opc = 20w ∨ opc = 21w ∨ opc = 23w ⇒
  asl_sim_both (SimdThreeSame scalar q u size opc d n m)
Proof
  DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
  CASES_TAC >>
  (ALL_TAC >-
   (START_TAC >>
    fs[three_same_ok_def, LET_THM] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC pair_rules >>
    READ_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    EXPAND_VALUE_TAC [pair_elem_def] >>
    LANE_VALUE_TAC >>
    FINISH_VALUE_TAC (wordsTheory.w2w_id :: pair_value_rules)))
QED
