Theory aslSimSimdShiftImm
Ancestors aslLemmas aslMemLemmas aslSimCryptoLemmas aslSimSimdArith aslSimSimdLanes
          aslSimSimdVec arm64Asl arm64Isa arm64Simd
Libs aslSimCryptoLib aslSimSimdLib aslMemLib wordsLib intLib

open aslSimCryptoLib aslSimSimdLib

val vector_widths = lane_widths @ [128]

val elem_rules = List.concat (map (fn total =>
  map (fn w => at_widths simd_elem_read (w, total)) (List.filter (fn w => w <= total) lane_widths) @
  map (fn w => at_widths simd_elem_set (w, total)) (List.filter (fn w => w <= total) lane_widths))
  vector_widths)

val execute_rules =
  [armv9_p30Theory.execute_aarch64_instrs_vector_shift_right_narrow_logical_def,
   armv9_p30Theory.execute_aarch64_instrs_vector_shift_left_sisd_def,
   armv9_p30Theory.execute_aarch64_instrs_vector_shift_left_insert_sisd_def,
   armv9_p31Theory.execute_aarch64_instrs_vector_shift_right_narrow_uniform_sisd_def,
   armv9_p31Theory.execute_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd_def,
   armv9_p31Theory.execute_aarch64_instrs_vector_shift_left_sat_sisd_def,
   armv9_p31Theory.execute_aarch64_instrs_vector_shift_right_insert_sisd_def,
   armv9_p31Theory.execute_aarch64_instrs_vector_shift_right_sisd_def,
   armv9_p31Theory.execute_aarch64_instrs_vector_shift_left_long_def]

val decode_cmp = crypto_compset (map crypto_equation_head execute_rules) []
val DECODE_TAC = CONV_TAC (DEPTH_CONV (fn t =>
  if can (match_term ``DecodeA64 pc opcode st``) t
  then computeLib.WEAK_CBV_CONV decode_cmp t else raise UNCHANGED))

val indices = map (fn k => EVAL ``index_list 0 ^(intSyntax.term_of_int (Arbint.fromInt (k - 1))) 1``)
  [1,2,4,8,16]

val foreach_rules = map (fn xs =>
  INST [``l:int list`` |-> xs]
    (INST_TYPE [alpha |-> ``:int``] (SPEC_ALL aslLemmasTheory.foreachM_rw))
  |> SIMP_RULE bool_ss [listTheory.list_case_def]) [``[]:int list``, ``(i:int)::xs``]

val EXPAND_EXECUTE_TAC =
  simp_tac numeric_ss (execute_rules @ indices @
    [armv9_p1Theory.id_def, LET_THM, combinTheory.UPDATE_EQ,
     sail2_valuesTheory.size_itself_int_def, lem_machine_wordTheory.size_itself_def])

Theorem imm_uint[local]:
  w2n (((h:word4) @@ (b:word3)):word7) = 8 * w2n h + w2n b
Proof
  wordsLib.Cases_on_word_value `h` >>
  wordsLib.Cases_on_word_value `b` >>
  EVAL_TAC
QED

Theorem imm_low_bound[local]:
  w2n (b:word3) < 8
Proof
  MATCH_ACCEPT_TAC (INST_TYPE [alpha |-> ``:3``] wordsTheory.w2n_lt
    |> SIMP_RULE numeric_ss [wordsTheory.dimword_def])
QED

Theorem right_amount[local]:
  8 * w2n (h:word4) + 8 ≤ top ⇒
  (&top - &w2n ((h @@ (b:word3)):word7) : int) = &(top - (8 * w2n h + w2n b)) ∧
  0 < top - (8 * w2n h + w2n b)
Proof
  strip_tac >>
  assume_tac imm_low_bound >>
  `8 * w2n h + w2n b ≤ top` by decide_tac >>
  asm_simp_tac bool_ss [imm_uint, integerTheory.INT_SUB] >>
  decide_tac
QED

Theorem left_amount[local]:
  bot ≤ 8 * w2n (h:word4) ⇒
  (&w2n ((h @@ (b:word3)):word7) - &bot : int) = &(8 * w2n h + w2n b - bot)
Proof
  strip_tac >>
  `bot ≤ 8 * w2n h + w2n b` by decide_tac >>
  asm_simp_tac bool_ss [imm_uint, integerTheory.INT_SUB]
QED

val amount_rules =
  List.concat (List.tabulate (15, fn index =>
    let
      val h = index + 1
      val width = if h < 2 then 8 else if h < 4 then 16 else if h < 8 then 32 else 64
      val immh = wordsSyntax.mk_word (Arbnum.fromInt h, Arbnum.fromInt 4)
      val right = INST [``h:word4`` |-> immh,
                        ``top:num`` |-> numSyntax.term_of_int (2 * width)] right_amount
      val left = INST [``h:word4`` |-> immh,
                       ``bot:num`` |-> numSyntax.term_of_int width] left_amount
    in
      SIMP_RULE value_ss [] left :: CONJUNCTS (SIMP_RULE value_ss [] right)
    end))

val part_rules = List.concat (map (fn th =>
  map (fn b => INST [``high:bool`` |-> b] th |> SIMP_RULE numeric_ss []) [``T``, ``F``])
  [simd_vpart_read64, simd_vpart_write64]) @
  map (at_width simd_vpart_read_scalar) [16,32] @
  map (at_width simd_vpart_write_scalar) [8,16,32]

val arithmetic_rules = List.concat (map (fn width =>
  map (fn th => at_width th width)
    [integer_subrange_word, simd_sat_q, simd_unsigned_sat_q]) lane_widths)

val LOOP_TAC =
  asm_simp_tac value_ss
    (amount_rules @ elem_rules @ foreach_rules @ part_rules @ arithmetic_rules @
     [simd_rshr, simd_shl_int_general, asl_int_word, sail2_state_monadTheory.assert_expS_def,
      armv9_p1Theory.Ones_def, armv9_p1Theory.sail_ones_def,
      sail2_operators_mwordsTheory.not_vec_def,
      sail2_operators_mwordsTheory.and_vec_def, sail2_operators_mwordsTheory.or_vec_def,
      sail2_operators_mwordsTheory.shiftl_def, sail2_operators_mwordsTheory.shiftr_def,
      sail2_operatorsTheory.shiftl_mword_def, sail2_operatorsTheory.shiftr_mword_def,
      sail2_valuesTheory.nat_of_int_def, combinTheory.I_THM, integerTheory.INT_ABS_NUM,
      integerTheory.NUM_OF_INT,
      integerTheory.int_ge, armv9_p1Theory.id_def, lemTheory.w2ui_def,
      sail2_concurrency_interfaceTheory.bind_def, combinTheory.UPDATE_EQ,
      armv9_p1Theory.Zeros_def, sail2_operators_mwordsTheory.zeros_def,
      undefined_overrideTheory.undefined_int0_def, undefined_overrideTheory.undefined_bool0_def,
      undefined_overrideTheory.undefined_bitvector0_def, bind_return_fail,
      pairTheory.pair_case_def, pairTheory.ELIM_UNCURRY, pairTheory.FST, pairTheory.SND, LET_THM,
      wordsTheory.w2w_id, wordsTheory.WORD_ALL_BITS,
      wordsTheory.WORD_EXTRACT_ZERO2, arithmeticTheory.ZERO_LESS_EQ, arithmeticTheory.SUB_0])

val word_reads = map (at_width simd_v_read_int_width) vector_widths

fun READ_TAC (g as (asms, _)) =
  let
    val (rel, prof) = relate_state asms
    val check = INST [``scalar:bool`` |-> F] (MATCH_MP simd_fp_check prof)
      |> SIMP_RULE bool_ss []
  in
    simp_tac numeric_ss (check :: map (fn th => MATCH_MP th rel) word_reads @ bind_simps @
      [combinTheory.UPDATE_EQ, wordsTheory.w2w_id,
       simd_update_qc_eval, simd_update_qc_setup, simd_update_qc_frame, pairTheory.FST, pairTheory.SND]) g
  end

fun READ_AFTER_QC_TAC (g as (asms, target)) =
  let
    val (rel, _) = relate_state asms
    val pattern = ``(V_read n 64 : (regstate, word64, exception) monadS)
      (asl with regstate := asl.regstate with
        <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
          int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>)``
    fun read_rule term =
      let
        val rule = PART_MATCH (lhs o rand) (at_width simd_v_read_int_width 64) term
        val premise = SIMP_CONV numeric_ss [simd_update_qc_frame] (lhand (concl rule))
      in
        MP rule (EQ_MP (SYM premise) rel)
      end
  in
    simp_tac numeric_ss (map read_rule (find_terms (can (match_term pattern)) target) @ bind_simps) g
  end

val lane_loops = List.concat (map (fn k =>
  let
    val count = funpow k numSyntax.mk_suc numSyntax.zero_tm
  in
    map (fn tm =>
      REWRITE_CONV [shift_imm_lanes_def, shift_narrow_lanes_def, shift_long_lanes_def] tm
      |> SIMP_RULE numeric_ss [LET_THM])
      [``shift_imm_lanes ^count u code esize amount n d``,
       ``shift_narrow_lanes ^count u code esize amount n``,
       ``shift_long_lanes ^count u esize amount n``]
  end) [1,2,4,8,16])

val low_extracts = map (fn w =>
  INST_TYPE [beta |-> word_type w, gamma |-> ``:128``] simd_extract_low
  |> SIMP_RULE numeric_ss []) lane_widths

val VALUE_TAC =
  simp_tac value_ss [shift_imm_value_def, shift_imm_size_def, LET_THM, get_vec] >>
  simp_tac value_ss
    (shift_imm_elem_def :: saturate_def :: LET_THM :: lane_loops) >>
  simp_tac value_ss (low_extracts @ lane_extracts @ lane_inserts @ lane_ints @ high_extracts @
    aslMemLib.insert_chains @ map (at_width simd_insert_whole_word) lane_widths @
    [simd_concat_low_half, wordsTheory.LSL_BITWISE, wordsTheory.LSL_ADD,
     integer_wordTheory.w2w_i2w, wordsTheory.w2n_w2w, wordsTheory.WORD_OR_CLAUSES,
     wordsTheory.SHIFT_ZERO, wordsTheory.w2w_id, wordsTheory.WORD_ALL_BITS,
     AC wordsTheory.WORD_OR_COMM wordsTheory.WORD_OR_ASSOC]) >>
  simp_tac value_ss
    [add_vec_word, wordsTheory.WORD_ADD_0, GSYM integer_wordTheory.word_i2w_add,
     integer_wordTheory.i2w_w2i, integer_wordTheory.i2w_pos, wordsTheory.n2w_w2n,
     rshr_def, integerTheory.INT_ADD_LID,
     AC wordsTheory.WORD_OR_COMM wordsTheory.WORD_OR_ASSOC]

val lane_masks = map (fn w => EVAL ``simd_lane_mask ^(numSyntax.term_of_int w)``) lane_widths

Theorem shift_imm_right[local]:
  opc = 0w ∨ opc = 2w ∨ opc = 4w ∨ opc = 6w ⇒
    asl_sim_both (SimdShiftImm scalar q u immh immb opc d n)
Proof
  DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
  Cases_on `scalar` >> Cases_on `q` >> Cases_on `u` >>
  wordsLib.Cases_on_word_value `immh` >>
  (ALL_TAC >-
   (START_TAC >>
    fs[simd_shift_imm_ok_def, LET_THM] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC >>
    READ_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC))
QED

Theorem shift_imm_bitwise[local]:
  opc = 8w ∨ opc = 10w ⇒
    asl_sim_both (SimdShiftImm scalar q u immh immb opc d n)
Proof
  DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
  Cases_on `scalar` >> Cases_on `q` >> Cases_on `u` >>
  wordsLib.Cases_on_word_value `immh` >>
  (ALL_TAC >-
   (START_TAC >>
    fs[simd_shift_imm_ok_def, LET_THM] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC >>
    READ_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC
    >> wordsLib.Cases_on_word_value `immb` >>
    simp_tac value_ss lane_masks >>
    (ALL_TAC >- blastLib.BBLAST_TAC)))
QED

Theorem shift_imm_sat[local]:
  opc = 12w ∨ opc = 14w ⇒
    asl_sim_both (SimdShiftImm scalar q u immh immb opc d n)
Proof
  DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
  Cases_on `scalar` >> Cases_on `q` >> Cases_on `u` >>
  wordsLib.Cases_on_word_value `immh` >>
  (ALL_TAC >-
   (START_TAC >>
    fs[simd_shift_imm_ok_def, LET_THM] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC >>
    READ_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC))
QED

Theorem shift_imm_narrow[local]:
  opc = 16w ∨ opc = 17w ∨ opc = 18w ∨ opc = 19w ⇒
    asl_sim_both (SimdShiftImm scalar q u immh immb opc d n)
Proof
  DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) >>
  Cases_on `scalar` >> Cases_on `q` >> Cases_on `u` >>
  wordsLib.Cases_on_word_value `immh` >>
  (ALL_TAC >-
   (START_TAC >>
    fs[simd_shift_imm_ok_def, LET_THM] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC >>
    READ_TAC >>
    READ_AFTER_QC_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC))
QED


Theorem shift_imm_long[local]:
  asl_sim_both (SimdShiftImm scalar q u immh immb 20w d n)
Proof
  Cases_on `scalar` >> Cases_on `q` >> Cases_on `u` >>
  wordsLib.Cases_on_word_value `immh` >>
  (ALL_TAC >-
   (START_TAC >>
    fs[simd_shift_imm_ok_def, LET_THM] >>
    DECODE_TAC >>
    EXPAND_EXECUTE_TAC >>
    LOOP_TAC >>
    READ_TAC >>
    WRITE_TAC >>
    CHECK_VALUE_TAC >>
    VALUE_TAC))
QED

Theorem asl_sim_simd_shift_imm:
  asl_sim_both (SimdShiftImm scalar q u immh immb opc d n)
Proof
  Cases_on `simd_shift_imm_ok scalar q u immh opc` >-
    (wordsLib.Cases_on_word_value `opc` >>
     (ALL_TAC >-
      (gvs[simd_shift_imm_ok_def, LET_THM] >>
       simp[shift_imm_right, shift_imm_bitwise, shift_imm_sat,
            shift_imm_narrow, shift_imm_long]))) >>
  simp[asl_sim_both_def, asl_sim_def, asl_sim_full_def, encode_def]
QED
