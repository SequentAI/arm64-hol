Theory aslSimSimdAcross
Ancestors aslLemmas aslSimCryptoLemmas aslSimSimdLanes arm64Crypto arm64Simd arm64Isa arm64Asl
Libs aslSimCryptoLib aslMemLib wordsLib

open aslSimCryptoLib

Theorem low64_signed[local]:
  (i2w (elem_int F 64 (v:word64)) : word64) = v
Proof
  simp[elem_int_def] >>
  Cases_on `word_bit 63 v` >>
  asm_simp_tac (srw_ss () ++ wordsLib.WORD_GROUND_ss ++ numSimps.REDUCE_ss)
    [integerTheory.int_sub, GSYM integer_wordTheory.word_i2w_add,
     integer_wordTheory.i2w_pos] >>
  EVAL_TAC
QED

Theorem elem_int_word[local]:
  dimindex(:α) ≤ 64 ⇒
  elem_int u (dimindex(:α)) (w2w (x:α word)) = (if u then &w2n x else w2i x)
Proof
  strip_tac >>
  `word_bit (dimindex(:α) - 1) (w2w x : word64) = word_msb x` by
    (asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss ++ numSimps.ARITH_ss)
       [wordsTheory.word_msb, wordsTheory.word_bit_def, wordsTheory.w2w,
        DECIDE ``0 < (d:num) ∧ d ≤ 64 ⇒ d - 1 < 64 ∧ d - 1 < d``, wordsTheory.DIMINDEX_GT_0]) >>
  Cases_on `u` >>
  asm_simp_tac (srw_ss()) [elem_int_def, wordsTheory.w2n_w2w, wordsTheory.dimword_def,
                           integer_wordTheory.w2i_eq_w2n] >>
  Cases_on `x` >>
  simp[wordsTheory.word_msb_n2w_numeric] >>
  Cases_on `n < INT_MIN(:α)` >> fs[]
QED

Theorem asl_int_word[local]:
  asl_Int (x:α word) u = returnS (if u then &w2n x else w2i x)
Proof
  Cases_on `u` >>
  simp[armv9_p1Theory.asl_Int_def, lemTheory.w2ui_def,
       sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.assert_expS_def,
       wordsTheory.word_len_def, wordsTheory.DIMINDEX_GT_0, integerTheory.INT_GT,
       bind_return_fail]
QED

Theorem lane_sum_suc[local]:
  nlanes ≠ 0 ⇒ lane_sum u esize nlanes v =
    FOLDL (λacc k. acc + elem_int u esize (elem esize (SUC k) v))
      (elem_int u esize (elem esize 0 v)) (GENLIST I (nlanes - 1))
Proof
  Induct_on `nlanes` >>
  simp[lane_sum_def] >>
  Cases_on `nlanes` >>
  fs[lane_sum_def, listTheory.GENLIST, listTheory.FOLDL_SNOC]
QED

Theorem elem_int_lane_best[local]:
  elem_int u esize (lane_best u least esize nlanes v) =
  FOLDL (λacc k. if (if least then elem_int u esize (elem esize (SUC k) v) < acc
                      else acc < elem_int u esize (elem esize (SUC k) v))
                  then elem_int u esize (elem esize (SUC k) v) else acc)
    (elem_int u esize (elem esize 0 v)) (GENLIST I nlanes)
Proof
  Cases_on `least` >>
  Induct_on `nlanes` >>
  simp[lane_best_def, LET_THM, listTheory.GENLIST, listTheory.FOLDL_SNOC] >>
  IF_CASES_TAC >> fs[]
QED

Theorem elem_int_mod[local]:
  (i2w (-&(2 ** esize)) : α word) = 0w ⇒
  (i2w (elem_int u esize x) : α word) = w2w x
Proof
  strip_tac >>
  simp[elem_int_def] >>
  Cases_on `u` >> Cases_on `word_bit (esize - 1) x` >>
  asm_simp_tac (srw_ss ()) [integerTheory.int_sub, GSYM integer_wordTheory.word_i2w_add,
                            integer_wordTheory.i2w_pos, wordsTheory.w2w_n2w]
QED

Theorem lane_sum_mod[local]:
  ∀count. (i2w (-&(2 ** esize)) : α word) = 0w ⇒
    (i2w (lane_sum F esize count v) : α word) =
    FOLDL (λ(acc:α word) k. acc + w2w (elem esize k v)) 0w (GENLIST I count)
Proof
  Induct >>
  simp[lane_sum_def, integer_wordTheory.i2w_0, listTheory.GENLIST,
       listTheory.FOLDL_SNOC, GSYM integer_wordTheory.word_i2w_add, elem_int_mod]
QED

Theorem put_lane_i2w[local]:
  dimindex(:α) ≤ 64 ⇒
  put_lane (dimindex(:α)) 0 (i2w x) = w2w (i2w x : α word)
Proof
  strip_tac >>
  asm_simp_tac (srw_ss () ++ wordsLib.SIZES_ss)
    [simd_put_lane_low, integer_wordTheory.w2w_i2w]
QED

val lane_sum_two =
  REWRITE_CONV [lane_sum_def] ``lane_sum u esize (SUC (SUC 0)) v``
  |> SIMP_RULE (bool_ss ++ numSimps.REDUCE_ss) []

Theorem addp_scalar_value[local]:
  across_value T F 3w 27w v = w2w ((w2w v:word64) + w2w (v >>> 64))
Proof
  CRYPTO_VALUE_TAC [across_value_def, LET_THM, lane_sum_two, integerTheory.INT_ADD_LID,
                   GSYM integer_wordTheory.word_i2w_add, low64_signed, put_lane_def, elem_def,
                   simd_lane_mask_def] >>
  blastLib.BBLAST_TAC
QED

Theorem asl_sim_addp_scalar[local]:
  asl_sim_both (SimdAcross T T F 3w 27w d n)
Proof
  START_CRYPTO_TAC >>
  qpat_x_assum `fetch _ _ = _` (PURE_REWRITE_TAC o single) >>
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
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >>
  VREG_VALUE_TAC >>
  CONV_TAC (DEPTH_CONV aslMemLib.VREG_ZEXT_CONV) >>
  CRYPTO_VALUE_TAC [addp_scalar_value, crypto_lane_extract, lane64_def,
                    aslMemLib.extract_w2w_64_128, wordsTheory.SHIFT_ZERO] >>
  blastLib.BBLAST_TAC
QED

val addv_rewrites =
  List.concat (map (fn bits =>
    let
      val sz = numSyntax.term_of_int bits
      val ty = fcpSyntax.mk_int_numeric_type bits
      val put = INST_TYPE [alpha |-> ty] put_lane_i2w
      val sum = INST [``esize:num`` |-> sz] (INST_TYPE [alpha |-> ty] (SPEC_ALL lane_sum_mod))
      fun apply th = MP th (EQT_ELIM (EVAL (lhand (concl th))))
    in
      [apply sum, SIMP_RULE (bool_ss ++ wordsLib.SIZES_ss) [] (apply put)]
    end) [8, 16, 32])

val addv_lanes =
  List.concat (map (fn bits =>
    let
      val ty = fcpSyntax.mk_int_numeric_type bits
      val mask = wordsSyntax.mk_word (Arbnum.- (Arbnum.pow (Arbnum.two, Arbnum.fromInt bits),
                                              Arbnum.one), Arbnum.fromInt 128)
      val x = mk_var ("x", wordsSyntax.mk_word_type ty)
      val narrow = blastLib.BBLAST_PROVE
        ``(^(numSyntax.term_of_int (bits - 1)) -- 0) (w2w ^x : word128) = w2w ^x``
    in
      narrow :: List.concat (List.tabulate (128 div bits, fn k =>
        let
          val lo = numSyntax.term_of_int (k * bits)
          val hi = numSyntax.term_of_int (k * bits + bits - 1)
          val field = wordsSyntax.mk_w2w (``w2w ((v:word128) >>> ^lo && ^mask) : word64``, ty)
        in
          map (REWRITE_RULE [wordsTheory.SHIFT_ZERO])
            (blastLib.BBLAST_PROVE ``(^hi >< ^lo) (v:word128) = ^field`` ::
             (if k * bits < 64 then
                [blastLib.BBLAST_PROVE ``(^hi >< ^lo) (w2w (v:word128):word64) = ^field``]
              else []))
        end))
    end) [8, 16, 32])

Theorem asl_sim_addv[local]:
  asl_sim_both (SimdAcross F q F sz 27w d n)
Proof
  Cases_on `q` >>
  wordsLib.Cases_on_word_value `sz` >>
  full_simp_tac (bool_ss ++ wordsLib.WORD_GROUND_ss ++ numSimps.REDUCE_ss)
    [asl_sim_both_def, asl_sim_def, asl_sim_full_def, encode_def, across_ok_def,
     listTheory.MEM] >>
  START_CRYPTO_TAC >>
  qpat_x_assum `fetch _ _ = _` (PURE_REWRITE_TAC o single) >>
  imp_res_tac state_rel_vreg64 >>
  RULE_ASSUM_TAC (REWRITE_RULE [Num_ABS_31_w2n]) >>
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
  NORMALIZE_VREG_TAC >>
  FINISH_VREG_TAC >>
  VREG_VALUE_TAC >>
  CONV_TAC (DEPTH_CONV aslMemLib.VREG_ZEXT_CONV) >>
  CRYPTO_VALUE_TAC ([across_value_def, LET_THM, aslMemLib.extract_w2w_64_128] @ addv_rewrites) >>
  CONV_TAC EVAL >>
  simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss)
    [wordsTheory.WORD_EXTRACT_COMP_THM, wordsTheory.word_extract_w2w] >>
  PURE_REWRITE_TAC addv_lanes >>
  simp_tac bool_ss [wordsTheory.WORD_ADD_0,
    AC wordsTheory.WORD_ADD_ASSOC wordsTheory.WORD_ADD_COMM]
QED


val subrange_word =
  List.map (fn bits =>
    INST_TYPE [alpha |-> fcpSyntax.mk_int_numeric_type bits] integer_subrange_word
    |> SIMP_RULE (bool_ss ++ wordsLib.SIZES_ss ++ intReduce.INT_REDUCE_ss) [])
    [8, 16, 32, 64]

val reduce_eqs = asl_int_word :: subrange_word
fun reduce_compset excluded =
  crypto_compset (excluded @ [``w2i``, ``int_min``, ``max_int``] @
    map crypto_equation_head reduce_eqs) reduce_eqs
  |> (fn cmp => computeLib.scrub_const cmp ``int_min``)
val read_reduce_cmp = reduce_compset [v_set]
fun READ_REDUCE_TAC g =
  if can vreg_result g then ALL_TAC g
  else Lib.with_flag (aslEvalLib.exec_compset, read_reduce_cmp)
    (Lib.with_flag (aslEvalLib.rounds_per_step, 2) STEP_TAC) g

val reduce_decoders =
  map (fn (name, family) =>
    prim_mk_const {Thy = "armv9_p30", Name =
      "decode_" ^ name ^ "_advsimd_aarch64_instrs_vector_reduce_" ^ family})
    [("saddlv", "add_long"), ("uaddlv", "add_long"), ("smaxv", "int_max"),
     ("umaxv", "int_max"), ("sminv", "int_max"), ("uminv", "int_max")]

val route_cmp = crypto_compset reduce_decoders []

val reduce_route_forms =
  map (fn opn =>
    let val base = wordsSyntax.mk_word (Arbnum.fromInt (0x0e300800 + opn * 4096), Arbnum.fromInt 32)
    in
      computeLib.WEAK_CBV_CONV route_cmp
        ``DecodeA64 pc
            (w2w (d:word5) || w2w (n:word5) << 5 || ((w2w (qbit:word1) << 30) ||
             (w2w (ubit:word1) << 29) || (w2w (sz:word2) << 22) || ^base))
            (asl with regstate := asl.regstate with
             <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
               int_reg := asl.regstate.int_reg⦇"SEE" ↦ -1⦈|>)``
    end) [3, 10, 26]

fun reduce_routes q u sz =
  map (fn th =>
    Q.INST [`qbit` |-> q, `ubit` |-> u, `sz` |-> sz] th
    |> CONV_RULE (LHS_CONV (RATOR_CONV (RAND_CONV (DEPTH_CONV wordsLib.WORD_GROUND_CONV))))
    |> CONV_RULE (RHS_CONV (computeLib.WEAK_CBV_CONV route_cmp)))
    reduce_route_forms

val all_reduce_routes =
  List.concat (map (fn u =>
    List.concat (map (reduce_routes `0w` u) [`0w`, `1w`] @
                 map (reduce_routes `1w` u) [`0w`, `1w`, `2w`])) [`0w`, `1w`])

val REWRITE_REDUCE_ROUTE_TAC =
  PURE_REWRITE_TAC [sail2_state_monadTheory.seqS_def] >>
  PURE_ONCE_REWRITE_TAC [sail2_state_monadTheory.bindS_def] >>
  CHANGED_TAC (PURE_REWRITE_TAC all_reduce_routes)

val elem_int_rewrites =
  List.concat (map (fn bits =>
    let
      val ty = fcpSyntax.mk_int_numeric_type bits
      val word = INST_TYPE [alpha |-> ty] elem_int_word
      val as_int = MP word (EQT_ELIM (EVAL (lhand (concl word))))
        |> SIMP_RULE (bool_ss ++ wordsLib.SIZES_ss) []
      val extract = INST_TYPE [alpha |-> ty, beta |-> ``:128``] simd_elem_extract
    in
      List.tabulate (128 div bits, fn k =>
        let
          val th = INST [``k:num`` |-> numSyntax.term_of_int k] extract
        in
          MP th (EQT_ELIM (EVAL (lhand (concl th))))
          |> SIMP_RULE (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss) [wordsTheory.w2w_id]
          |> GSYM
          |> AP_TERM ``elem_int u ^(numSyntax.term_of_int bits)``
          |> CONV_RULE (RHS_CONV (REWR_CONV as_int))
        end)
    end) [8, 16, 32])

val EVAL_REDUCE_LANES_TAC = PURE_REWRITE_TAC
  (map (fn k => EVAL ``GENLIST I ^(numSyntax.term_of_int k)``) [3, 7, 15])

Theorem reduce_read_low[local]:
  hi < 64 ⇒ ((hi >< lo) (w2w (v:word128):word64) : α word) = (hi >< lo) v
Proof
  strip_tac >>
  PURE_ONCE_REWRITE_TAC [wordsTheory.WORD_w2w_EXTRACT] >>
  simp[wordsTheory.WORD_EXTRACT_COMP_THM] >>
  rw[arithmeticTheory.MIN_DEF] >>
  `hi = 63` by decide_tac >>
  simp[]
QED

Theorem reduce_output[local]:
  dimindex(:α) ≤ 128 ⇒ ((127 >< 0) (v:α word):word128) = w2w v
Proof
  strip_tac >>
  simp[wordsTheory.word_extract_def, wordsTheory.WORD_ALL_BITS]
QED

Theorem reduce_low[local]:
  dimindex(:α) = SUC h ∧ dimindex(:α) ≤ 128 ⇒
  (h -- 0) (w2w (v:α word):word128) = w2w v
Proof
  strip_tac >>
  PURE_REWRITE_TAC [wordsTheory.WORD_BITS_EXTRACT] >>
  `(h -- 0) v = v` by (irule wordsTheory.WORD_ALL_BITS >> decide_tac) >>
  `((h >< 0) (w2w (v:α word):word128):word128) = (h >< 0) v` by
    (irule wordsTheory.word_extract_w2w >> simp[]) >>
  pop_assum SUBST1_TAC >> simp[wordsTheory.word_extract_def]
QED

val REDUCE_NORMALIZE_TAC =
  simp_tac (bool_ss ++ numSimps.REDUCE_ss)
    [Num_ABS_31_w2n, vreg_index_cond, listTheory.LENGTH_LUPDATE,
     LUPDATE_LUPDATE_same, combinTheory.I_THM, combinTheory.UPDATE_EQ,
     arithmeticTheory.SUB_0, arithmeticTheory.ZERO_LESS_EQ, integer_wordTheory.i2w_pos]

val REDUCE_WRITE_TAC =
  asm_simp_tac bool_ss [EL_LUPDATE_same, vreg_index_lt, w2w_vreg_low] >>
  CONV_TAC (DEPTH_CONV aslMemLib.VREG_ZEXT_CONV)

Theorem asl_sim_addlv[local]:
  asl_sim_both (SimdAcross F q u sz 3w d n)
Proof
  Cases_on `u` >>
  Cases_on `q` >>
  wordsLib.Cases_on_word_value `sz` >>
  full_simp_tac (bool_ss ++ wordsLib.WORD_GROUND_ss ++ numSimps.REDUCE_ss)
    [asl_sim_both_def, asl_sim_def, asl_sim_full_def, encode_def, across_ok_def,
     listTheory.MEM] >>
  START_CRYPTO_TAC >>
  qpat_x_assum `fetch _ _ = _` (PURE_REWRITE_TAC o single) >>
  REWRITE_REDUCE_ROUTE_TAC >>
  imp_res_tac state_rel_vreg64 >>
  RULE_ASSUM_TAC (REWRITE_RULE [Num_ABS_31_w2n]) >>
  READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >>
  READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >>
  READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >>
  READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >>
  READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >>
  READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >>
  READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >>
  READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >>
  HIDE_VREG_RESULT_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  REDUCE_NORMALIZE_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  REDUCE_NORMALIZE_TAC >>
  FINISH_VREG_TAC >>
  VREG_VALUE_TAC >>
  CONV_TAC (DEPTH_CONV aslMemLib.VREG_ZEXT_CONV) >>
  Q.UNABBREV_TAC `crypto_result` >>
  NORMALIZE_VREG_INDEX_TAC >>
  REDUCE_WRITE_TAC >>
  CRYPTO_VALUE_TAC ([across_value_def, LET_THM, lane_sum_suc, aslMemLib.extract_w2w_64_128] @
    List.map (fn bits => INST_TYPE [alpha |-> fcpSyntax.mk_int_numeric_type bits] put_lane_i2w
      |> SIMP_RULE (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss) []) [16, 32, 64]) >>
  EVAL_REDUCE_LANES_TAC >>
  simp_tac (bool_ss ++ numSimps.REDUCE_ss) [listTheory.FOLDL] >>
  simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss)
    ([wordsTheory.WORD_EXTRACT_COMP_THM, wordsTheory.word_extract_w2w, reduce_read_low] @ elem_int_rewrites) >>
  simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss)
    [integerTheory.INT_ADD_ASSOC, reduce_output, reduce_low]
QED


Theorem reduce_limit[local]:
  (if y < (x:int) then y else x) = int_min x y ∧
  (if x < y then y else x) = max_int x y
Proof
  rw[integerTheory.INT_MIN, armv9_p1Theory.max_int_def] >>
  intLib.ARITH_TAC
QED

Theorem put_lane_best[local]:
  dimindex(:α) = esize ∧ esize ≤ 64 ∧ (i2w (-&(2 ** esize)) : α word) = 0w ⇒
  put_lane esize 0 (lane_best u least esize nlanes v) =
  w2w (i2w (elem_int u esize (lane_best u least esize nlanes v)) : α word)
Proof
  strip_tac >>
  `(i2w (elem_int u esize (lane_best u least esize nlanes v)) : α word) =
   w2w (lane_best u least esize nlanes v)` by simp[elem_int_mod] >>
  asm_rewrite_tac [] >>
  qpat_x_assum `dimindex(:α) = esize` (SUBST_ALL_TAC o SYM) >>
  asm_simp_tac bool_ss [simd_put_lane_low]
QED

val minmax_rewrites = map (fn bits =>
  let
    val ty = fcpSyntax.mk_int_numeric_type bits
    val th = INST_TYPE [alpha |-> ty] put_lane_best
      |> INST [``esize:num`` |-> numSyntax.term_of_int bits]
  in
    MP th (EQT_ELIM (EVAL (lhand (concl th))))
    |> REWRITE_RULE [elem_int_lane_best]
  end) [8, 16, 32]

val FINISH_MINMAX_TAC =
  CRYPTO_VALUE_TAC ([across_value_def, LET_THM, aslMemLib.extract_w2w_64_128, reduce_output] @ minmax_rewrites) >>
  EVAL_REDUCE_LANES_TAC

Theorem asl_sim_maxv[local]:
  asl_sim_both (SimdAcross F q u sz 10w d n)
Proof
  Cases_on `u` >>
  Cases_on `q` >>
  wordsLib.Cases_on_word_value `sz` >>
  full_simp_tac (bool_ss ++ wordsLib.WORD_GROUND_ss ++ numSimps.REDUCE_ss)
    [asl_sim_both_def, asl_sim_def, asl_sim_full_def, encode_def, across_ok_def,
     listTheory.MEM] >>
  START_CRYPTO_TAC >>
  qpat_x_assum `fetch _ _ = _` (PURE_REWRITE_TAC o single) >>
  REWRITE_REDUCE_ROUTE_TAC >>
  imp_res_tac state_rel_vreg64 >>
  RULE_ASSUM_TAC (REWRITE_RULE [Num_ABS_31_w2n]) >>
  READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >>
  READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >>
  READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >>
  READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >>
  READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >>
  READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >>
  READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >>
  READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >>
  HIDE_VREG_RESULT_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  REDUCE_NORMALIZE_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  REDUCE_NORMALIZE_TAC >>
  FINISH_VREG_TAC >>
  VREG_VALUE_TAC >>
  CONV_TAC (DEPTH_CONV aslMemLib.VREG_ZEXT_CONV) >>
  Q.UNABBREV_TAC `crypto_result` >>
  NORMALIZE_VREG_INDEX_TAC >>
  REDUCE_WRITE_TAC >>
  FINISH_MINMAX_TAC >>
  simp_tac (bool_ss ++ numSimps.REDUCE_ss) [listTheory.FOLDL, reduce_limit] >>
  simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss)
    ([wordsTheory.WORD_EXTRACT_COMP_THM, wordsTheory.word_extract_w2w, reduce_read_low, reduce_output, reduce_low] @ elem_int_rewrites)
QED

Theorem asl_sim_minv[local]:
  asl_sim_both (SimdAcross F q u sz 26w d n)
Proof
  Cases_on `u` >>
  Cases_on `q` >>
  wordsLib.Cases_on_word_value `sz` >>
  full_simp_tac (bool_ss ++ wordsLib.WORD_GROUND_ss ++ numSimps.REDUCE_ss)
    [asl_sim_both_def, asl_sim_def, asl_sim_full_def, encode_def, across_ok_def,
     listTheory.MEM] >>
  START_CRYPTO_TAC >>
  qpat_x_assum `fetch _ _ = _` (PURE_REWRITE_TAC o single) >>
  REWRITE_REDUCE_ROUTE_TAC >>
  imp_res_tac state_rel_vreg64 >>
  RULE_ASSUM_TAC (REWRITE_RULE [Num_ABS_31_w2n]) >>
  READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >>
  READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >>
  READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >>
  READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >>
  READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >>
  READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >>
  READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >>
  READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >> READ_REDUCE_TAC >>
  HIDE_VREG_RESULT_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  REDUCE_NORMALIZE_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  REDUCE_NORMALIZE_TAC >>
  FINISH_VREG_TAC >>
  VREG_VALUE_TAC >>
  CONV_TAC (DEPTH_CONV aslMemLib.VREG_ZEXT_CONV) >>
  Q.UNABBREV_TAC `crypto_result` >>
  NORMALIZE_VREG_INDEX_TAC >>
  REDUCE_WRITE_TAC >>
  FINISH_MINMAX_TAC >>
  simp_tac (bool_ss ++ numSimps.REDUCE_ss) [listTheory.FOLDL, reduce_limit] >>
  simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss)
    ([wordsTheory.WORD_EXTRACT_COMP_THM, wordsTheory.word_extract_w2w, reduce_read_low, reduce_output, reduce_low] @ elem_int_rewrites)
QED

val across_opcode_eqs = map (fn opn =>
  ISPECL [``opc:word5``, opn] wordsTheory.w2n_11
  |> CONV_RULE (LHS_CONV (RAND_CONV EVAL))) [``3w:word5``, ``10w:word5``, ``26w:word5``]

Theorem asl_sim_simd_across:
  asl_sim_both (SimdAcross scalar q u sz opc d n)
Proof
  Cases_on `across_ok scalar q u sz opc`
  >- (Cases_on `scalar` >>
      fs[across_ok_def, asl_sim_addp_scalar] >>
      gvs (across_opcode_eqs @ [asl_sim_addlv, asl_sim_maxv, asl_sim_minv, asl_sim_addv])) >>
  simp[asl_sim_both_def, asl_sim_def, asl_sim_full_def, encode_def]
QED
