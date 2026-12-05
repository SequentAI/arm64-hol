structure aslSimSimdByElementLib =
struct

open HolKernel boolLib bossLib
open arm64IsaTheory arm64SimdTheory aslSimSimdArithTheory aslSimSimdLanesTheory
open aslSimCryptoLib aslSimSimdLib aslSimSimdThreeSameLib

val register_index = List.tabulate (2, fn hi =>
  let
    val bit = wordsSyntax.mk_wordii (hi, 1)
    val mask = wordsSyntax.mk_wordii (16 * hi, 5)
    val concat = REWRITE_CONV [sail2_operators_mwordsTheory.concat_vec_def]
      ``(concat_vec ^bit (rm:word4) :word5)``
    val register = ``(w2w (rm:word4) :word5) || ^mask``
  in
    blastLib.BBLAST_PROVE (mk_eq (rhs (concl concat), register))
  end)

val shl_rules = map (fn w =>
  INST [``n:num`` |-> numSyntax.term_of_int w] simd_shl_int
  |> SIMP_RULE numeric_ss []) [16,32]

fun READ_FEATURES_TAC thms =
  READ_TAC >>
  qpat_assum `arm64_asl_full asl` (fn full =>
    PURE_REWRITE_TAC (map (fn th => MATCH_MP th full) thms)) >>
  READ_TAC

fun decode_tactic features rules =
  DECODE_WITH_TAC (crypto_compset (map crypto_equation_head (features @ rules))
    [undefined_overrideTheory.undefined_range0_def])

val INDEX_CASES_TAC =
  Cases_on `l` >> Cases_on `mbit` >> Cases_on `h`

fun LOOP_TAC extra =
  aslSimSimdThreeSameLib.LOOP_TAC
    (register_index @ part_rules @ extra @
     [sail2_operators_mwordsTheory.concat_vec_def, undefined_overrideTheory.undefined_range0_def])

val lane_loops = map (fn k =>
  let
    val count = funpow k numSyntax.mk_suc numSyntax.zero_tm
  in
    REWRITE_CONV [by_element_lanes_def] ``by_element_lanes ^count u code esize index n m d``
    |> SIMP_RULE numeric_ss [LET_THM]
  end) [1,2,4,8]

fun VALUE_TAC extra =
  simp_tac value_ss [by_element_value_def, LET_THM, get_vec, listTheory.MEM, wordsTheory.WORD_OR_CLAUSES] >>
  simp_tac value_ss (extra @ listTheory.MEM :: LET_THM :: lane_loops) >>
  simp_tac value_ss high_extracts >>
  LANE_VALUE_TAC

end
