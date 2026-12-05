Theory aslSimSimdRdm
Ancestors aslLemmas aslMemLemmas aslSimCryptoLemmas aslSimSimdArith aslSimSimdLanes
          aslSimSimdVec arm64Asl arm64Isa arm64Simd
Libs aslSimCryptoLib aslSimSimdLib aslSimSimdThreeSameLib wordsLib

open aslSimCryptoLib aslSimSimdLib

Theorem simd_rdm_enabled:
  arm64_asl_full asl ⇒
  HaveQRDMLAHExt ()
    (asl with regstate := asl.regstate with
      <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>) =
  {(Value T, asl with regstate := asl.regstate with
      <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>)}
Proof
  simp[armv9_p4Theory.HaveQRDMLAHExt_def, armv9_p1Theory.IsFeatureImplemented_def,
       sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.read_regS_def,
       sail2_state_monadTheory.readS_def, sail2_state_monadTheory.bindS_def,
       sail2_state_monadTheory.returnS_def, armv9_typesTheory.FeatureImpl_ref_def,
       arm64_asl_full_def] >>
  REWRITE_TAC [asl_features_v94_eq] >>
  EVAL_TAC
QED

Theorem simd_rdm_elem:
  dimindex(:α) ≤ 64 ⇒
  w2w (rdm_elem adding (dimindex(:α)) (w2w (a:α word)) (w2w (b:α word))
         (w2w (c:α word))) : α word =
  i2w (saturate_int F (dimindex(:α))
        (rshr T (if adding then w2i c * &(2 ** dimindex(:α)) + 2 * (w2i a * w2i b)
                 else w2i c * &(2 ** dimindex(:α)) - 2 * (w2i a * w2i b))
          (dimindex(:α))))
Proof
  simp[rdm_elem_def, elem_int_word, saturate_def, LET_THM,
       integer_wordTheory.w2w_i2w, integerTheory.INT_MUL_ASSOC]
QED

val execute_rdm =
  armv9_p31Theory.execute_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd_def

val DECODE_TAC = DECODE_WITH_TAC (crypto_compset
  (map crypto_equation_head [armv9_p4Theory.HaveQRDMLAHExt_def, execute_rdm]) [])

val (_, EXPAND_EXECUTE_TAC) = aslSimSimdThreeSameLib.execution_tactics [execute_rdm]

val left_shifts = map (fn w =>
  INST [``n:num`` |-> numSyntax.term_of_int w] simd_shl_int
  |> SIMP_RULE numeric_ss []) [16,32]

val rdm_loops = map (fn k =>
  let
    val count = funpow k numSyntax.mk_suc numSyntax.zero_tm
  in
    REWRITE_CONV [rdm_lanes_def] ``rdm_lanes ^count adding esize n m d``
    |> SIMP_RULE numeric_ss []
  end) [1,2,4,8]

Theorem three_extension_rdm:
  opc = 16w ∨ opc = 17w ⇒ asl_sim_full (SimdThreeExtension scalar q u size opc d n m)
Proof
  DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
  aslSimSimdThreeSameLib.CASES_TAC >>
  (ALL_TAC >-
   (START_TAC >>
    fs[three_extension_ok_def] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    aslSimSimdThreeSameLib.LOOP_TAC left_shifts >>
    READ_TAC >>
    qpat_assum `arm64_asl_full asl` (fn full =>
      PURE_REWRITE_TAC [MATCH_MP simd_rdm_enabled full]) >>
    READ_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    simp_tac value_ss (extension_value_def :: get_vec :: LET_THM :: rdm_loops) >>
    aslSimSimdThreeSameLib.LANE_VALUE_TAC >>
    simp_tac value_ss (map (at_width simd_rdm_elem) [16,32])))
QED
