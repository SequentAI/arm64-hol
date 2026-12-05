Theory aslSimSimdDot
Ancestors aslLemmas aslMemLemmas aslSimCryptoLemmas aslSimSimdArith aslSimSimdLanes
          aslSimSimdVec arm64Asl arm64Isa arm64Simd
Libs aslSimCryptoLib aslSimSimdLib aslSimSimdThreeSameLib wordsLib

open aslSimCryptoLib aslSimSimdLib

Theorem simd_dotprod_enabled:
  arm64_asl_full asl ⇒
  HaveDOTPExt ()
    (asl with regstate := asl.regstate with
      <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>) =
  {(Value T, asl with regstate := asl.regstate with
      <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>)}
Proof
  simp[armv9_p4Theory.HaveDOTPExt_def, armv9_p1Theory.IsFeatureImplemented_def,
       sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.read_regS_def,
       sail2_state_monadTheory.readS_def, sail2_state_monadTheory.bindS_def,
       sail2_state_monadTheory.returnS_def, armv9_typesTheory.FeatureImpl_ref_def,
       arm64_asl_full_def] >>
  REWRITE_TAC [asl_features_v94_eq] >>
  EVAL_TAC
QED

Theorem simd_i8mm_enabled:
  arm64_asl_full asl ⇒
  HaveInt8MatMulExt ()
    (asl with regstate := asl.regstate with
      <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>) =
  {(Value T, asl with regstate := asl.regstate with
      <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>)}
Proof
  simp[armv9_p4Theory.HaveInt8MatMulExt_def, armv9_p1Theory.IsFeatureImplemented_def,
       sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.read_regS_def,
       sail2_state_monadTheory.readS_def, sail2_state_monadTheory.bindS_def,
       sail2_state_monadTheory.returnS_def, armv9_typesTheory.FeatureImpl_ref_def,
       arm64_asl_full_def] >>
  REWRITE_TAC [asl_features_v94_eq] >>
  EVAL_TAC
QED

Theorem simd_byte_products:
  (acc:word32) + i2w (byte_products (SUC k) un um i j n m) =
  acc + i2w (byte_products k un um i j n m) +
  i2w (elem_int un 8 (elem 8 (i + k) n) * elem_int um 8 (elem 8 (j + k) m))
Proof
  REWRITE_TAC [byte_products_def, GSYM integer_wordTheory.word_i2w_add,
               wordsTheory.WORD_ADD_ASSOC]
QED

Theorem simd_dot_lanes:
  dot_lanes (SUC k) un um indexed index n m d =
  dot_lanes k un um indexed index n m d ||
  (w2w ((w2w (elem 32 k d):word32) +
    i2w (byte_products 4 un um (4 * k) (4 * (if indexed then index else k)) n m))
    :word128) << (32 * k)
Proof
  simp_tac (numeric_ss ++ wordsLib.WORD_GROUND_ss)
    [dot_lanes_def, LET_THM, at_width simd_put_lane_widen 32,
     at_width narrow_word_arithmetic 32, integer_wordTheory.w2w_i2w]
QED

val execute_rules =
  [armv9_p30Theory.execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_dotp_def,
   armv9_p31Theory.execute_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_usdot_def,
   armv9_p30Theory.execute_aarch64_instrs_vector_arithmetic_binary_uniform_mat_mul_int_mla_def]

val DECODE_TAC = DECODE_WITH_TAC (crypto_compset
  (map crypto_equation_head
    (armv9_p4Theory.HaveDOTPExt_def :: armv9_p4Theory.HaveInt8MatMulExt_def :: execute_rules)) [])

val (_, EXPAND_EXECUTE_TAC) = aslSimSimdThreeSameLib.execution_tactics execute_rules

val dot_loops = map (fn k =>
  let
    val count = funpow k numSyntax.mk_suc numSyntax.zero_tm
  in
    REWRITE_CONV [simd_dot_lanes, CONJUNCT1 dot_lanes_def]
      ``dot_lanes ^count un um indexed index n m d``
    |> SIMP_RULE numeric_ss []
  end) [2,4]

val matrix_loops =
  REWRITE_CONV [matrix_lanes_def]
    ``matrix_lanes ^(funpow 4 numSyntax.mk_suc numSyntax.zero_tm) un um n m d``
  |> SIMP_RULE numeric_ss [LET_THM]

val byte_sums = map (fn k =>
  let
    val count = funpow k numSyntax.mk_suc numSyntax.zero_tm
  in
    REWRITE_CONV [simd_byte_products, CONJUNCT1 byte_products_def, integer_wordTheory.i2w_0,
                  wordsTheory.WORD_ADD_0]
      ``(acc:word32) + i2w (byte_products ^count un um i j n m)``
    |> SIMP_RULE numeric_ss []
  end) [4,8]

val LOOP_TAC = aslSimSimdThreeSameLib.LOOP_TAC
  (indices @ [armv9_p3Theory.MatMulAdd_def, add_vec_int_word, wordsTheory.word_len_def,
   sail2_operators_mwordsTheory.concat_vec_def, GSYM integer_wordTheory.word_i2w_add])

val VALUE_TAC =
  simp_tac value_ss (extension_value_def :: get_vec :: LET_THM :: matrix_loops :: dot_loops) >>
  aslSimSimdThreeSameLib.LANE_VALUE_TAC >>
  simp_tac value_ss (byte_sums @ lane_extracts @ lane_ints @
    [at_width narrow_word_arithmetic 32, w2w_w2w_wide, integer_wordTheory.w2w_i2w,
     integer_wordTheory.i2w_0, wordsTheory.WORD_ADD_0, wordsTheory.w2w_id,
     GSYM integer_wordTheory.word_i2w_add,
     AC wordsTheory.WORD_ADD_COMM wordsTheory.WORD_ADD_ASSOC,
     AC wordsTheory.WORD_OR_COMM wordsTheory.WORD_OR_ASSOC])

Theorem three_extension_dot_matrix:
  opc = 18w ∨ opc = 19w ∨ opc = 20w ∨ opc = 21w ⇒
  asl_sim_full (SimdThreeExtension scalar q u size opc d n m)
Proof
  DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
  aslSimSimdThreeSameLib.CASES_TAC >>
  (ALL_TAC >-
   (START_TAC >>
    fs[three_extension_ok_def] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC >>
    READ_TAC >>
    qpat_assum `arm64_asl_full asl` (fn full =>
      PURE_REWRITE_TAC (map (fn th => MATCH_MP th full)
        [simd_dotprod_enabled, simd_i8mm_enabled])) >>
    READ_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC))
QED
