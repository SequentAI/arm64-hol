Theory aslSimSimdPermute
Ancestors aslSimCryptoLemmas aslSimSimdLanes arm64Crypto arm64Simd arm64Isa arm64Asl aslLemmas aslMemLemmas
Libs aslSimCryptoLib aslMemLib wordsLib

open aslSimCryptoLib

val permute_decoders =
  map (fn name =>
         prim_mk_const {Thy = "armv9_p31", Name = "decode_" ^ name ^
           "_advsimd_aarch64_instrs_vector_transfer_vector_permute_" ^
           (case String.sub (name, 0) of #"u" => "unzip" | #"z" => "zip" | _ => "transpose")})
    ["uzp1", "trn1", "zip1", "uzp2", "trn2", "zip2"]

val route_cmp = crypto_compset permute_decoders []

val permute_route_forms =
  map (fn k =>
    let
      val base = wordsSyntax.mk_word (Arbnum.fromInt (0x0e000800 + k * 4096), Arbnum.fromInt 32)
    in
      computeLib.WEAK_CBV_CONV route_cmp
        ``DecodeA64 pc
            (w2w (d:word5) || w2w (m:word5) << 16 || w2w (n:word5) << 5 ||
             (w2w (qbit:word1) << 30 || w2w (sz:word2) << 22 || ^base))
            (asl with regstate := asl.regstate with
             <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
               int_reg := asl.regstate.int_reg⦇"SEE" ↦ -1⦈|>)``
    end) [1, 2, 3, 5, 6, 7]

fun permute_routes q sz =
  map (fn th =>
    Q.INST [`qbit` |-> q, `sz` |-> sz] th
    |> CONV_RULE (LHS_CONV (RATOR_CONV (RAND_CONV (DEPTH_CONV wordsLib.WORD_GROUND_CONV))))
    |> CONV_RULE (RHS_CONV (computeLib.WEAK_CBV_CONV route_cmp)))
    permute_route_forms

val all_permute_routes =
  List.concat (map (permute_routes `0w`) [`0w`, `1w`, `2w`] @
               map (permute_routes `1w`) [`0w`, `1w`, `2w`, `3w`])

Theorem permute_2d_value[local]:
  simd_permute_ok T 3w opc ⇒
  simd_permute_value T 3w opc a b =
    lanes64 (lane64 (if w2n opc < 4 then 0 else 1) a)
            (lane64 (if w2n opc < 4 then 0 else 1) b)
Proof
  wordsLib.Cases_on_word_value `opc` >>
  CONV_TAC EVAL >>
  blastLib.BBLAST_TAC
QED

val START_PERMUTE_TAC =
  wordsLib.Cases_on_word_value `opc` >>
  full_simp_tac (bool_ss ++ wordsLib.WORD_GROUND_ss)
    [asl_sim_both_def, asl_sim_def, asl_sim_full_def, encode_def, simd_permute_ok_def] >>
  START_CRYPTO_TAC >>
  qpat_x_assum `fetch _ _ = _` (PURE_REWRITE_TAC o single) >>
  PURE_REWRITE_TAC [sail2_state_monadTheory.seqS_def] >>
  PURE_ONCE_REWRITE_TAC [sail2_state_monadTheory.bindS_def] >>
  CHANGED_TAC (PURE_REWRITE_TAC all_permute_routes) >>
  imp_res_tac state_rel_vreg64 >>
  RULE_ASSUM_TAC (REWRITE_RULE [Num_ABS_31_w2n])

val READ_PERMUTE_TAC = crypto_read_step []

fun lane_mask bits =
  wordsSyntax.mk_word (Arbnum.- (Arbnum.pow (Arbnum.two, bits), Arbnum.one),
                       Arbnum.fromInt 128)

val mask_wideners =
  map (fn bits =>
    let val mask = lane_mask (Arbnum.fromInt bits)
    in blastLib.BBLAST_PROVE
         ``(w2w (w2w ((v:word128) && ^mask) : word64) : word128) && ^mask = v && ^mask``
    end) [8, 16, 32, 64]

val narrow_lanes =
  List.concat (map (fn bits =>
    let val mask = lane_mask (Arbnum.fromInt bits)
    in
      List.tabulate (64 div bits, fn k =>
        let val shift = numSyntax.term_of_int (k * bits)
        in
          blastLib.BBLAST_PROVE
            ``(63 -- 0) (((v:word128) && ^mask) << ^shift) = (v && ^mask) << ^shift``
          |> REWRITE_RULE [wordsTheory.SHIFT_ZERO]
        end)
    end) [8, 16, 32])

Theorem permute_mask64[local]:
  (63 -- 0) (v:word128) = v && 0xFFFFFFFFFFFFFFFFw
Proof
  blastLib.BBLAST_TAC
QED

Theorem permute_read_lane[local]:
  lo + bits ≤ 128 ⇒
  (w2w (((z:2048 word) >>> lo) && ((1w << bits) - 1w)) : word128) =
  ((127 >< 0) z : word128) >>> lo && ((1w << bits) - 1w)
Proof
  simp[GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >>
  rpt strip_tac >>
  Cases_on `x < bits` >>
  asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss ++ numSimps.ARITH_ss)
    [wordsTheory.w2w, wordsTheory.word_lsr_def, wordsTheory.word_and_def,
     wordsTheory.word_extract_def, wordsTheory.word_bits_def] >>
  PURE_REWRITE_TAC [GSYM wordsTheory.word_sub_def] >>
  asm_simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.ARITH_ss)
    [wordsTheory.SHIFT_1_SUB_1]
QED

val normalize_reads =
  List.concat (map (fn bits =>
    List.tabulate (128 div bits, fn k =>
      let
        val th = INST [``lo:num`` |-> numSyntax.term_of_int (k * bits),
                       ``bits:num`` |-> numSyntax.term_of_int bits] permute_read_lane
      in
        MP th (EQT_ELIM (EVAL (lhand (concl th))))
        |> SIMP_RULE (bool_ss ++ wordsLib.WORD_GROUND_ss) [wordsTheory.SHIFT_ZERO]
      end)) [8, 16, 32, 64])

fun SLICE_MASK_CONV t =
  let
    open wordsSyntax
    val _ = if (is_w2w t orelse is_word_extract t orelse is_word_bits t orelse is_word_concat t)
               andalso type_of t = ``:word128`` then () else raise UNCHANGED
    val slice = if is_w2w t then fst (dest_w2w t) else t
    fun shifted w =
      if is_word_lsr w then
        let val (v, lo) = dest_word_lsr w in (v, numSyntax.dest_numeral lo) end
      else if is_word_concat w then (w, Arbnum.zero)
      else raise UNCHANGED
    fun source w =
      if is_word_extract w then
        let val (_, lo, v, _) = dest_word_extract w in (v, numSyntax.dest_numeral lo) end
      else if is_word_bits w then
        let val (_, lo, v) = dest_word_bits w
        in if numSyntax.int_of_term lo = 0 then shifted v else raise UNCHANGED end
      else if is_w2w w then
        let val (inner, _) = dest_w2w w
        in
          if is_word_lsr inner then shifted inner
          else source inner
        end
      else if is_word_concat w then (w, Arbnum.zero)
      else raise UNCHANGED
    fun source_width w =
      if is_w2w w then Arbnum.min (size_of w, source_width (fst (dest_w2w w)))
      else if is_word_bits w then
        let val (hi, lo, _) = dest_word_bits w
        in Arbnum.fromInt (numSyntax.int_of_term hi - numSyntax.int_of_term lo + 1) end
      else size_of w
    val (raw, lo) = source slice
    fun base w = if type_of w = ``:word128`` then w else fst (dest_w2w w)
    val (v, lo, inputs) =
      case Lib.total dest_word_concat raw of
        SOME (upper, lower) =>
          if Arbnum.< (lo, size_of lower) then (base lower, lo, [base upper, base lower])
          else (base upper, Arbnum.- (lo, size_of lower), [base upper, base lower])
      | NONE => (base raw, lo, [base raw])
    val rhs = mk_word_and (mk_word_lsr (v, numSyntax.mk_numeral lo),
                           lane_mask (source_width slice))
    val equation = mk_eq (t, rhs)
    val abstract = map (fn (i, w) =>
      w |-> variant (free_vars equation) (mk_var ("lane_source" ^ Int.toString i, type_of w)))
      (Lib.enumerate 0 inputs)
    val instance = map (fn {redex, residue} => residue |-> redex) abstract
  in
    INST instance (EQT_ELIM (aslEvalLib.memo_eq_conv (subst abstract equation)))
  end

val REWRITE_PERMUTE_TAC =
  CRYPTO_VALUE_TAC [crypto_insert_lanes64, crypto_lane_extract, GSYM w2w_vreg_low] >>
  REWRITE_TAC [simd_insert_low] >>
  CONV_TAC (DEPTH_CONV aslMemLib.BFI_INTRO_CONV) >>
  CRYPTO_VALUE_TAC (aslMemLib.insert_chains @
    [permute_2d_value, simd_permute_ok_def, lane32_def, lane64_def, lanes64_def,
     aslMemLib.extract_w2w_64_128,
     EL_LUPDATE_same, vreg_index_lt, LET_THM])

val permute_value_eqs = List.concat (map (fn q =>
  List.concat (map (fn size => map (fn opcode =>
    EVAL ``simd_permute_value ^q ^size ^opcode (a:word128) (b:word128)``)
    [``1w:word3``, ``2w:word3``, ``3w:word3``, ``5w:word3``, ``6w:word3``, ``7w:word3``])
    [``0w:word2``, ``1w:word2``, ``2w:word2``])) [``F``, ``T``])

Theorem asl_sim_permute_8b[local]:
  asl_sim_both (SimdPermute F 0w opc d n m)
Proof
  START_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  NONSECURE_VREG_TAC >>
  HIDE_VREG_RESULT_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >>
  CONV_TAC (DEPTH_CONV aslMemLib.VREG_ZEXT_CONV) >>
  VREG_VALUE_TAC >>
  Q.UNABBREV_TAC `crypto_result` >>
  NORMALIZE_VREG_INDEX_TAC >>
  REWRITE_PERMUTE_TAC >>
  PURE_REWRITE_TAC permute_value_eqs >>
  simp_tac (bool_ss ++ intReduce.INT_REDUCE_ss) [Num_ABS_31_w2n, vreg_index_cond, w2w_vreg_low] >>
  NORMALIZE_VREG_INDEX_TAC >>
  CONV_TAC (DEPTH_CONV SLICE_MASK_CONV) >>
  PURE_REWRITE_TAC normalize_reads >>
  PURE_REWRITE_TAC [wordsTheory.w2w_id, wordsTheory.WORD_ALL_BITS] >>
  NORMALIZE_VREG_INDEX_TAC >>
  PURE_REWRITE_TAC [GSYM (CONJUNCT1 (CONJUNCT2 wordsTheory.WORD_BITS_OVER_BITWISE))] >>
  simp_tac bool_ss
    (mask_wideners @ [wordsTheory.WORD_OR_CLAUSES, wordsTheory.SHIFT_ZERO,
                      AC wordsTheory.WORD_OR_ASSOC wordsTheory.WORD_OR_COMM] @ narrow_lanes)
QED

Theorem asl_sim_permute_4h[local]:
  asl_sim_both (SimdPermute F 1w opc d n m)
Proof
  START_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  NONSECURE_VREG_TAC >>
  HIDE_VREG_RESULT_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >>
  CONV_TAC (DEPTH_CONV aslMemLib.VREG_ZEXT_CONV) >>
  VREG_VALUE_TAC >>
  Q.UNABBREV_TAC `crypto_result` >>
  NORMALIZE_VREG_INDEX_TAC >>
  REWRITE_PERMUTE_TAC >>
  PURE_REWRITE_TAC permute_value_eqs >>
  simp_tac (bool_ss ++ intReduce.INT_REDUCE_ss) [Num_ABS_31_w2n, vreg_index_cond, w2w_vreg_low] >>
  NORMALIZE_VREG_INDEX_TAC >>
  CONV_TAC (DEPTH_CONV SLICE_MASK_CONV) >>
  PURE_REWRITE_TAC normalize_reads >>
  PURE_REWRITE_TAC [wordsTheory.w2w_id, wordsTheory.WORD_ALL_BITS] >>
  NORMALIZE_VREG_INDEX_TAC >>
  PURE_REWRITE_TAC [GSYM (CONJUNCT1 (CONJUNCT2 wordsTheory.WORD_BITS_OVER_BITWISE))] >>
  simp_tac bool_ss
    (mask_wideners @ [wordsTheory.WORD_OR_CLAUSES, wordsTheory.SHIFT_ZERO,
                      AC wordsTheory.WORD_OR_ASSOC wordsTheory.WORD_OR_COMM] @ narrow_lanes)
QED

Theorem asl_sim_permute_2s[local]:
  asl_sim_both (SimdPermute F 2w opc d n m)
Proof
  START_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  NONSECURE_VREG_TAC >>
  HIDE_VREG_RESULT_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >>
  CONV_TAC (DEPTH_CONV aslMemLib.VREG_ZEXT_CONV) >>
  VREG_VALUE_TAC >>
  Q.UNABBREV_TAC `crypto_result` >>
  NORMALIZE_VREG_INDEX_TAC >>
  REWRITE_PERMUTE_TAC >>
  PURE_REWRITE_TAC permute_value_eqs >>
  simp_tac (bool_ss ++ intReduce.INT_REDUCE_ss) [Num_ABS_31_w2n, vreg_index_cond, w2w_vreg_low] >>
  NORMALIZE_VREG_INDEX_TAC >>
  CONV_TAC (DEPTH_CONV SLICE_MASK_CONV) >>
  PURE_REWRITE_TAC normalize_reads >>
  PURE_REWRITE_TAC [wordsTheory.w2w_id, wordsTheory.WORD_ALL_BITS] >>
  NORMALIZE_VREG_INDEX_TAC >>
  PURE_REWRITE_TAC [GSYM (CONJUNCT1 (CONJUNCT2 wordsTheory.WORD_BITS_OVER_BITWISE))] >>
  simp_tac bool_ss
    (mask_wideners @ [wordsTheory.WORD_OR_CLAUSES, wordsTheory.SHIFT_ZERO,
                      AC wordsTheory.WORD_OR_ASSOC wordsTheory.WORD_OR_COMM] @ narrow_lanes)
QED

Theorem asl_sim_permute_16b[local]:
  asl_sim_both (SimdPermute T 0w opc d n m)
Proof
  START_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  NONSECURE_VREG_TAC >>
  HIDE_VREG_RESULT_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >>
  CONV_TAC (DEPTH_CONV aslMemLib.VREG_ZEXT_CONV) >>
  VREG_VALUE_TAC >>
  Q.UNABBREV_TAC `crypto_result` >>
  NORMALIZE_VREG_INDEX_TAC >>
  REWRITE_PERMUTE_TAC >>
  PURE_REWRITE_TAC permute_value_eqs >>
  simp_tac (bool_ss ++ intReduce.INT_REDUCE_ss) [Num_ABS_31_w2n, vreg_index_cond, w2w_vreg_low] >>
  NORMALIZE_VREG_INDEX_TAC >>
  CONV_TAC (LHS_CONV (DEPTH_CONV SLICE_MASK_CONV)) >>
  PURE_REWRITE_TAC normalize_reads >>
  PURE_REWRITE_TAC [wordsTheory.w2w_id, wordsTheory.WORD_ALL_BITS] >>
  NORMALIZE_VREG_INDEX_TAC >>
  PURE_REWRITE_TAC [GSYM (CONJUNCT1 (CONJUNCT2 wordsTheory.WORD_BITS_OVER_BITWISE))] >>
  simp_tac bool_ss
    (mask_wideners @ [wordsTheory.WORD_OR_CLAUSES, wordsTheory.SHIFT_ZERO,
                      AC wordsTheory.WORD_OR_ASSOC wordsTheory.WORD_OR_COMM] @ narrow_lanes)
QED

Theorem asl_sim_permute_8h[local]:
  asl_sim_both (SimdPermute T 1w opc d n m)
Proof
  START_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  NONSECURE_VREG_TAC >>
  HIDE_VREG_RESULT_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >>
  CONV_TAC (DEPTH_CONV aslMemLib.VREG_ZEXT_CONV) >>
  VREG_VALUE_TAC >>
  Q.UNABBREV_TAC `crypto_result` >>
  NORMALIZE_VREG_INDEX_TAC >>
  REWRITE_PERMUTE_TAC >>
  PURE_REWRITE_TAC permute_value_eqs >>
  simp_tac (bool_ss ++ intReduce.INT_REDUCE_ss) [Num_ABS_31_w2n, vreg_index_cond, w2w_vreg_low] >>
  NORMALIZE_VREG_INDEX_TAC >>
  CONV_TAC (DEPTH_CONV SLICE_MASK_CONV) >>
  PURE_REWRITE_TAC normalize_reads >>
  PURE_REWRITE_TAC [wordsTheory.w2w_id, wordsTheory.WORD_ALL_BITS] >>
  NORMALIZE_VREG_INDEX_TAC >>
  PURE_REWRITE_TAC [GSYM (CONJUNCT1 (CONJUNCT2 wordsTheory.WORD_BITS_OVER_BITWISE))] >>
  simp_tac bool_ss
    (mask_wideners @ [wordsTheory.WORD_OR_CLAUSES, wordsTheory.SHIFT_ZERO,
                      AC wordsTheory.WORD_OR_ASSOC wordsTheory.WORD_OR_COMM] @ narrow_lanes)
QED

Theorem asl_sim_permute_4s[local]:
  asl_sim_both (SimdPermute T 2w opc d n m)
Proof
  START_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  NONSECURE_VREG_TAC >>
  HIDE_VREG_RESULT_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >>
  CONV_TAC (DEPTH_CONV aslMemLib.VREG_ZEXT_CONV) >>
  VREG_VALUE_TAC >>
  Q.UNABBREV_TAC `crypto_result` >>
  NORMALIZE_VREG_INDEX_TAC >>
  REWRITE_PERMUTE_TAC >>
  PURE_REWRITE_TAC permute_value_eqs >>
  simp_tac (bool_ss ++ intReduce.INT_REDUCE_ss) [Num_ABS_31_w2n, vreg_index_cond, w2w_vreg_low] >>
  NORMALIZE_VREG_INDEX_TAC >>
  CONV_TAC (DEPTH_CONV SLICE_MASK_CONV) >>
  PURE_REWRITE_TAC normalize_reads >>
  PURE_REWRITE_TAC [wordsTheory.w2w_id, wordsTheory.WORD_ALL_BITS] >>
  NORMALIZE_VREG_INDEX_TAC >>
  PURE_REWRITE_TAC [GSYM (CONJUNCT1 (CONJUNCT2 wordsTheory.WORD_BITS_OVER_BITWISE))] >>
  simp_tac bool_ss
    (mask_wideners @ [wordsTheory.WORD_OR_CLAUSES, wordsTheory.SHIFT_ZERO,
                      AC wordsTheory.WORD_OR_ASSOC wordsTheory.WORD_OR_COMM] @ narrow_lanes)
QED

Theorem asl_sim_permute_2d[local]:
  asl_sim_both (SimdPermute T 3w opc d n m)
Proof
  START_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >> READ_PERMUTE_TAC >>
  NONSECURE_VREG_TAC >>
  HIDE_VREG_RESULT_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >>
  CONV_TAC (DEPTH_CONV aslMemLib.VREG_ZEXT_CONV) >>
  VREG_VALUE_TAC >>
  Q.UNABBREV_TAC `crypto_result` >>
  NORMALIZE_VREG_INDEX_TAC >>
  REWRITE_PERMUTE_TAC >>
  CONV_TAC (RHS_CONV EVAL) >>
  simp_tac (bool_ss ++ intReduce.INT_REDUCE_ss) [Num_ABS_31_w2n, vreg_index_cond, w2w_vreg_low] >>
  NORMALIZE_VREG_INDEX_TAC >>
  CONV_TAC (DEPTH_CONV SLICE_MASK_CONV) >>
  PURE_REWRITE_TAC normalize_reads >>
  PURE_REWRITE_TAC [wordsTheory.w2w_id, wordsTheory.WORD_ALL_BITS] >>
  NORMALIZE_VREG_INDEX_TAC >>
  PURE_REWRITE_TAC [permute_mask64] >>
  PURE_REWRITE_TAC [GSYM (CONJUNCT1 (CONJUNCT2 wordsTheory.WORD_BITS_OVER_BITWISE))] >>
  simp_tac bool_ss
    (mask_wideners @ [wordsTheory.WORD_OR_CLAUSES, wordsTheory.SHIFT_ZERO,
                      AC wordsTheory.WORD_OR_ASSOC wordsTheory.WORD_OR_COMM] @ narrow_lanes)
QED

Theorem asl_sim_simd_permute:
  asl_sim_both (SimdPermute q sz opc d n m)
Proof
  Cases_on `q` >>
  wordsLib.Cases_on_word_value `sz` >>
  simp[asl_sim_permute_8b, asl_sim_permute_4h, asl_sim_permute_2s, asl_sim_permute_16b,
       asl_sim_permute_8h, asl_sim_permute_4s, asl_sim_permute_2d,
       asl_sim_both_def, asl_sim_def, asl_sim_full_def, encode_def, simd_permute_ok_def]
QED
