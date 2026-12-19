Theory aslSimSimdCopy
Ancestors aslLemmas aslSimCryptoLemmas aslSimSimdLanes aslSimSimdVec aslMemLemmas
          arm64Simd arm64Isa arm64Asl integer_word
Libs aslSimCryptoLib aslMemLib wordsLib intLib

open aslSimCryptoLib

fun COPY_STEP_TAC g = Lib.with_flag (aslEvalLib.rounds_per_step, 2) STEP_TAC g

fun COPY_LHS_TAC g =
  Lib.with_flag (aslEvalLib.rounds_per_step, 2) aslEvalLib.EXEC_LHS_STEP_TAC g

val copy_decoders =
  [``armv9_p25$decode_dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd``,
   ``armv9_p25$decode_dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd``,
   ``armv9_p25$decode_dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup``,
   ``armv9_p26$decode_ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert``,
   ``armv9_p26$decode_ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert``,
   ``armv9_p30$decode_smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed``,
   ``armv9_p31$decode_umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned``]

val copy_executors =
  [``armv9_p25$execute_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd``,
   ``armv9_p25$execute_aarch64_instrs_vector_transfer_integer_dup``,
   ``armv9_p26$execute_aarch64_instrs_vector_transfer_vector_insert``,
   ``armv9_p26$execute_aarch64_instrs_vector_transfer_integer_insert``,
   ``armv9_p30$execute_aarch64_instrs_vector_transfer_integer_move_signed``,
   ``armv9_p31$execute_aarch64_instrs_vector_transfer_integer_move_unsigned``]

val copy_route_cmp = crypto_compset copy_decoders []
val foreachE_equations = fst (Defn.tprove_no_defn
  ((sail2_monadic_combinatorsTheory.foreachE_def, sail2_monadic_combinatorsTheory.foreachE_ind),
   WF_REL_TAC `measure (LENGTH o FST)` >> rw[]))

val copy_decode_cmp = crypto_compset (``foreachE`` :: ``shl_int`` :: copy_executors)
  [foreachE_equations, sail2_valuesAuxiliaryTheory.shl_int_rw]

fun copy_route fields extra =
  let
    val base = wordsSyntax.mk_word (Arbnum.fromInt fields, Arbnum.fromInt 32)
  in
    computeLib.WEAK_CBV_CONV copy_route_cmp
      ``DecodeA64 pc (w2w (d:word5) || w2w (n:word5) << 5 ||
           (^base || w2w (imm5:word5) << 16 || ^extra))
        (asl with regstate := asl.regstate with
          <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
            int_reg := asl.regstate.int_reg⦇"SEE" ↦ -1⦈|>)``
  end

val copy_routes =
  (0x6e000400, copy_route 0x6e000400 ``(w2w (imm4:word4) << 11) :word32``) ::
  map (fn base => (base, copy_route base ``0w:word32``))
    (0x5e000400 :: map (fn imm4 => 0x0e000400 + 2048 * imm4) [0,1,5,7] @
     map (fn imm4 => 0x4e000400 + 2048 * imm4) [0,1,3,5,7])

Theorem copy_gpr_widths[local]:
  (w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) ⇒
  ((&w:int) = 8 ∨ (&w:int) = 16 ∨ (&w:int) = 32 ∨ (&w:int) = 64)
Proof
  strip_tac >> simp[]
QED

Theorem copy_read_general[local]:
  state_rel s asl ∧ (dimindex(:α) = 8 ∨ dimindex(:α) = 16 ∨
    dimindex(:α) = 32 ∨ dimindex(:α) = 64) ⇒
  (X_read (&w2n (n:word5)) (&dimindex(:α)) :
    (regstate, α word, exception) monadS)
    (asl with regstate := asl.regstate with
      <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>) =
  {(Value (w2w (gpr functional_storage s n):α word),
    asl with regstate := asl.regstate with
      <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>)}
Proof
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
  Cases_on `n = 31w` >>
  drule_then assume_tac copy_gpr_widths >>
  imp_res_tac state_rel_gpr >>
  strip_assume_tac (Q.INST [`d` |-> `n`] crypto_reg_bound) >>
  COPY_LHS_TAC >> COPY_LHS_TAC >> COPY_LHS_TAC >> COPY_LHS_TAC >>
  COPY_LHS_TAC >> COPY_LHS_TAC >> COPY_LHS_TAC >> COPY_LHS_TAC >>
  COPY_LHS_TAC >> COPY_LHS_TAC >> COPY_LHS_TAC >> COPY_LHS_TAC >>
  COPY_LHS_TAC >> COPY_LHS_TAC >> COPY_LHS_TAC >> COPY_LHS_TAC >>
  qpat_x_assum `dimindex(:α) = 8 ∨ _` strip_assume_tac >>
  asm_simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ intReduce.INT_REDUCE_ss ++ numSimps.REDUCE_ss)
    [gpr_def, EVAL ``functional_storage.get_reg s.regs n``,
     wordsTheory.WORD_w2w_EXTRACT, wordsTheory.WORD_AND_CLAUSES,
     wordsTheory.WORD_ALL_BITS, wordsTheory.w2w_n2w,
     pred_setTheory.EQUAL_SING, pairTheory.PAIR_EQ, sail2_state_monadTheory.state_result_11,
     arm64AslTheory.update_lambda, combinTheory.I_THM] >>
  simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss)
    [GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >>
  rpt strip_tac >>
  asm_simp_tac (bool_ss ++ fcpLib.FCP_ss ++ wordsLib.SIZES_ss ++ numSimps.ARITH_ss)
    [wordsTheory.word_extract_def, wordsTheory.word_bits_def, wordsTheory.w2w, combinTheory.o_DEF] >>
  gvs[wordsTheory.word_0, integerTheory.NUM_OF_INT, DECIDE ``(x:num) ≤ y ⇔ x < SUC y``]
QED

Theorem copy_dup_loop[local]:
  elements * dimindex(:α) ≤ dimindex(:β) ⇒
  foreachM (MAP (λk. &k:int) (GENLIST I elements)) (init:β word)
      (λk acc. Elem_set acc k (&dimindex(:α)) (v:α word)) =
  returnS (FOLDL (λacc k. bit_field_insert (k * dimindex(:α) + dimindex(:α) - 1)
                                         (k * dimindex(:α)) v acc)
                 init (GENLIST I elements))
Proof
  strip_tac >>
  qmatch_goalsub_abbrev_tac `FOLDL combine _ _` >>
  `FOLDL combine init (GENLIST I elements) =
    FOLDL (λacc k. combine acc (Num k)) init (MAP (λk. &k:int) (GENLIST I elements))`
    by (simp[rich_listTheory.FOLDL_MAP, combinTheory.o_DEF] >>
        CONV_TAC (DEPTH_CONV ETA_CONV) >> REFL_TAC) >>
  pop_assum SUBST1_TAC >>
  irule foreach_pure >>
  simp[listTheory.MEM_MAP, listTheory.MEM_GENLIST] >>
  rpt strip_tac >>
  asm_simp_tac bool_ss [Abbr `combine`, integerTheory.NUM_OF_INT] >>
  irule simd_elem_set >>
  irule arithmeticTheory.LESS_EQ_TRANS >>
  qexists_tac `elements * dimindex(:α)` >>
  simp_tac bool_ss [arithmeticTheory.LE_MULT_RCANCEL] >>
  decide_tac
QED

val model_copy_defs =
  [armv9_p25Theory.execute_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd_def,
   armv9_p25Theory.execute_aarch64_instrs_vector_transfer_integer_dup_def,
   armv9_p26Theory.execute_aarch64_instrs_vector_transfer_vector_insert_def,
   armv9_p26Theory.execute_aarch64_instrs_vector_transfer_integer_insert_def,
   armv9_p30Theory.execute_aarch64_instrs_vector_transfer_integer_move_signed_def,
   armv9_p31Theory.execute_aarch64_instrs_vector_transfer_integer_move_unsigned_def]

val copy_opcode_decodes = ref (Redblackmap.mkDict Int.compare : (int, thm) Redblackmap.dict)

fun copy_decode code =
  case Redblackmap.peek (!copy_opcode_decodes, code) of
    SOME th => th
  | NONE =>
    let
      val imm5 = code div 65536 mod 32
      val imm4 = code div 2048 mod 16
      val opcode = code - imm5 * 65536
      val base = if code div 536870912 mod 2 = 1 then opcode - imm4 * 2048 else opcode
      fun lit (value, bits) = wordsSyntax.mk_word (Arbnum.fromInt value, Arbnum.fromInt bits)
      val route = assoc base copy_routes
        |> INST [``imm5:word5`` |-> lit (imm5, 5), ``imm4:word4`` |-> lit (imm4, 4)]
        |> CONV_RULE (LHS_CONV (RATOR_CONV (RAND_CONV (DEPTH_CONV wordsLib.WORD_GROUND_CONV))))
      val th = CONV_RULE (RHS_CONV (computeLib.WEAK_CBV_CONV copy_decode_cmp)) route
    in
      copy_opcode_decodes := Redblackmap.insert (!copy_opcode_decodes, code, th);
      th
    end

fun COPY_DECODE_TAC (goal as (_, target)) =
  let
    val term = find_term (can (match_term ``DecodeA64 pc opcode st``)) target
    fun opcode_fields t =
      if wordsSyntax.is_word_or t then opcode_fields (snd (wordsSyntax.dest_word_or t))
      else Arbnum.toInt (wordsSyntax.dest_word_literal t)
    val code = opcode_fields (rand (rator term))
  in
    PURE_ONCE_REWRITE_TAC [copy_decode code] goal
  end

val copy_numeric = bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss ++ intReduce.INT_REDUCE_ss
val vector_read_rules = map (fn w =>
  INST_TYPE [alpha |-> fcpSyntax.mk_int_numeric_type w] simd_v_read
  |> SIMP_RULE copy_numeric []) [64, 128]
val general_read_rules = map (fn w =>
  INST_TYPE [alpha |-> fcpSyntax.mk_int_numeric_type w] copy_read_general
  |> SIMP_RULE copy_numeric []) [8, 16, 32, 64]

val copy_lane_sizes = [8, 16, 32, 64]
fun lane_type bits = fcpSyntax.mk_int_numeric_type bits

fun copy_elem_widths (bits, total) =
  [alpha |-> lane_type bits, beta |-> lane_type total]

val elem_read_rules = List.concat (map (fn bits => map (fn total =>
  INST_TYPE (copy_elem_widths (bits, total)) simd_elem_read
  |> SIMP_RULE copy_numeric []) [64, 128]) copy_lane_sizes)

val elem_write_rules = map (fn bits =>
  INST_TYPE (copy_elem_widths (bits, 128)) simd_elem_set
  |> SIMP_RULE copy_numeric []) copy_lane_sizes

val loop_cmp = crypto_compset
  [``bit_field_insert``, ``returnS``, ``word_modify``] []

fun dup_loop_rule (bits, total) =
  let
    val elements = numSyntax.term_of_int (total div bits)
    val upper = rhs (concl (EVAL ``&^elements - 1:int``))
    val indices = TRANS (EVAL ``MAP (λk. &k:int) (GENLIST I ^elements)``)
                        (SYM (EVAL ``index_list 0 ^upper 1``))
    val th = INST_TYPE (copy_elem_widths (bits, total)) copy_dup_loop
      |> INST [``elements:num`` |-> elements]
      |> SIMP_RULE copy_numeric [indices]
  in
    CONV_RULE (RHS_CONV (RAND_CONV (computeLib.WEAK_CBV_CONV loop_cmp))) th
  end

val dup_loop_rules = List.concat (map (fn bits =>
  map dup_loop_rule (map (fn width => (bits, width))
    (if bits = 64 then [64, 128] else [bits, 64, 128]))) copy_lane_sizes)

val copy_model_simps =
  [sail2_valuesTheory.make_the_value_def, sail2_valuesTheory.size_itself_int_def,
   lem_machine_wordTheory.size_itself_def, sail2_concurrency_interfaceTheory.bind_def,
   sail2_state_monadTheory.assert_expS_def, bind_return_fail,
   undefined_overrideTheory.undefined_bitvector0_def, armv9_p1Theory.id_def, LET_THM]

fun copy_assumptions asms =
  let
    val rel = ASSUME (List.find (can (match_term ``state_rel s asl``)) asms |> valOf)
    val profile = ASSUME (List.find (fn a =>
        can (match_term ``arm64_asl_ok asl``) a orelse
        can (match_term ``arm64_asl_full asl``) a) asms |> valOf)
    val prof = if can (match_term ``arm64_asl_ok asl``) (concl profile)
               then DISJ1 profile ``arm64_asl_full (asl:regstate sequential_state)``
               else DISJ2 ``arm64_asl_ok (asl:regstate sequential_state)`` profile
  in
    (rel, prof)
  end

val copy_bind_simps =
  [sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def,
   pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY,
   pairTheory.pair_case_def, sail2_state_monadTheory.state_result_case_def,
   pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY,
   pred_setTheory.UNION_EMPTY]

fun COPY_READ_TAC (g as (asms, _)) =
  let
    val (rel, prof) = copy_assumptions asms
    val checks = map (fn b => INST [``scalar:bool`` |-> b] (MATCH_MP simd_fp_check prof)
      |> SIMP_RULE bool_ss []) [``T``, ``F``]
    val simps = checks @
      map (fn th => MATCH_MP th rel) (vector_read_rules @ general_read_rules)
  in
    asm_simp_tac copy_numeric
      (wordsTheory.w2w_id :: simps @ elem_read_rules @ elem_write_rules @ dup_loop_rules @
       copy_bind_simps @
       [arm64AslTheory.update_lambda, combinTheory.UPDATE_EQ,
        arithmeticTheory.ZERO_LESS_EQ, arithmeticTheory.SUB_0, simd_insert_all]) g
  end

fun COPY_WRITE_TAC write_reg effect_th (g as (asms, target)) =
  let
    val (rel, prof) = copy_assumptions asms
    val pattern = ``^write_reg (&w2n (d:word5)) sz (v:α word)
      (asl with regstate := asl.regstate with
        <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
          int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>)``
    val write = find_term (can (match_term pattern)) target
    val (terms, types) = match_term pattern write
    val rule = INST terms (INST_TYPE types effect_th)
    val width_ok = EQT_ELIM (SIMP_CONV copy_numeric [] (rand (rand (lhand (concl rule)))))
    val effect = MP rule (CONJ rel (CONJ prof width_ok))
      |> SIMP_RULE copy_numeric (sail2_state_monadTheory.seqS_def :: copy_bind_simps)
  in
    STRIP_ASSUME_TAC effect g
  end

val copy_insert_all_rules = map (fn w =>
  INST_TYPE [alpha |-> lane_type w] simd_insert_all
  |> SIMP_RULE copy_numeric []) copy_lane_sizes

val copy_value_ss = copy_numeric ++ wordsLib.WORD_GROUND_ss ++ numSimps.SUC_FILTER_ss
val copy_value_defs =
  [simd_copy_size_def, simd_copy_index_def, simd_copy_source_index_def,
   simd_copy_gpr_def, simd_copy_insert_def, get_vec, LET_THM]

val COPY_PREPARE_TAC =
  qpat_x_assum `fetch _ _ = _` (PURE_REWRITE_TAC o single) >>
  PURE_REWRITE_TAC [sail2_state_monadTheory.seqS_def] >>
  PURE_ONCE_REWRITE_TAC [sail2_state_monadTheory.bindS_def]

val COPY_VDEST_TAC =
  qexists_tac `next` >>
  asm_simp_tac copy_numeric [] >>
  qmatch_goalsub_abbrev_tac `functional_storage.put_vec d expected _` >>
  qpat_x_assum `state_rel (advance _) next` mp_tac >>
  qmatch_goalsub_abbrev_tac `functional_storage.put_vec d actual _` >>
  `expected = actual` suffices_by simp[] >>
  qunabbrev_tac `expected` >>
  qunabbrev_tac `actual`

val COPY_PROFILE_TAC =
  simp[arm64_asl_ok_def, arm64_asl_full_def, arm64_asl_config_def,
       armv9_typesTheory.FPCR_ref_def,
       combinTheory.APPLY_UPDATE_THM, armv9_typesTheory.PSTATE_ref_def,
       armv9_typesTheory.FeatureImpl_ref_def, armv9_typesTheory.SCTLR_EL1_ref_def,
       armv9_typesTheory.HCR_EL2_ref_def, armv9_typesTheory.CPACR_EL1_ref_def,
       armv9_typesTheory.CPTR_EL2_ref_def, armv9_typesTheory.CPTR_EL3_ref_def,
       armv9_typesTheory.TCR_EL1_ref_def, armv9_typesTheory.EDSCR_ref_def,
       armv9_typesTheory.SCR_EL3_ref_def, armv9_typesTheory.MPAM3_EL3_ref_def,
       armv9_typesTheory.MPAM2_EL2_ref_def, armv9_typesTheory.SPESampleInFlight_ref_def,
       armv9_typesTheory.max_implemented_smeveclen_ref_def, armv9_typesTheory.ZCR_EL3_ref_def]

Theorem copy_general_profile[local]:
  (arm64_asl_ok asl ⇒
   arm64_asl_ok (asl with regstate := asl.regstate with
      <|bitvector_64_reg := asl.regstate.bitvector_64_reg⦇"_PC" ↦ pc; STRING #"R" suffix ↦ x⦈;
        bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>)) ∧
  (arm64_asl_full asl ⇒
   arm64_asl_full (asl with regstate := asl.regstate with
      <|bitvector_64_reg := asl.regstate.bitvector_64_reg⦇"_PC" ↦ pc; STRING #"R" suffix ↦ x⦈;
        bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>))
Proof
  COPY_PROFILE_TAC
QED

Theorem copy_pc_profile[local]:
  (arm64_asl_ok asl ⇒
   arm64_asl_ok (asl with regstate := asl.regstate with
      <|bitvector_64_reg := asl.regstate.bitvector_64_reg⦇"_PC" ↦ pc⦈;
        bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>)) ∧
  (arm64_asl_full asl ⇒
   arm64_asl_full (asl with regstate := asl.regstate with
      <|bitvector_64_reg := asl.regstate.bitvector_64_reg⦇"_PC" ↦ pc⦈;
        bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>))
Proof
  COPY_PROFILE_TAC
QED

Theorem copy_general_write[local]:
  state_rel s asl ∧ (arm64_asl_ok asl ∨ arm64_asl_full asl) ∧
  (dimindex(:α) = 32 ∨ dimindex(:α) = 64) ⇒
  ∃next. seqS (X_set (&w2n (d:word5)) (&dimindex(:α)) (v:α word))
    (bindS (read_regS BranchTaken_ref)
      (λtaken. if taken then returnS () else write_regS PC_ref (s.pc + 4w)))
    (asl with regstate := asl.regstate with
      <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
        int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>) =
    {(Value (), next)} ∧
    state_rel (advance (set_gpr functional_storage d (w2w v) s)) next ∧
    (arm64_asl_ok asl ⇒ arm64_asl_ok next) ∧
    (arm64_asl_full asl ⇒ arm64_asl_full next)
Proof
  DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) >>
  `((&dimindex(:α):int) = 32 ∨ (&dimindex(:α):int) = 64)` by (fs[]) >>
  strip_assume_tac crypto_reg_bound >>
  Cases_on `d = 31w` >>
  COPY_STEP_TAC >> COPY_STEP_TAC >> COPY_STEP_TAC >> COPY_STEP_TAC >>
  COPY_STEP_TAC >> COPY_STEP_TAC >> COPY_STEP_TAC >> COPY_STEP_TAC >>
  COPY_STEP_TAC >> COPY_STEP_TAC >> COPY_STEP_TAC >> COPY_STEP_TAC >>
  COPY_STEP_TAC >> COPY_STEP_TAC >> COPY_STEP_TAC >> COPY_STEP_TAC >>
  COPY_STEP_TAC >> COPY_STEP_TAC >> COPY_STEP_TAC >> COPY_STEP_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  irule_at (Pos hd) EQ_REFL >>
  rpt conj_tac >>~-
  ([`state_rel (advance _) _`],
   fs[state_rel_def, advance_def, set_gpr_def, gpr_rel_def, flag_rel_def,
      vreg_rel_def, armv9_typesTheory.PC_ref_def, armv9_typesTheory.SP_EL0_ref_def,
      armv9_typesTheory.FPCR_ref_def, armv9_typesTheory.FPSR_ref_def,
      armv9_typesTheory.PSTATE_ref_def, armv9_typesTheory.Z_ref_def,
      combinTheory.APPLY_UPDATE_THM, word5_eq_n2w, arm64IsaTheory.functional_storage_def] >>
   rw[] >> fs[]) >>
  REWRITE_TAC [copy_general_profile, copy_pc_profile]
QED

val COPY_VWRITE_TAC = COPY_WRITE_TAC ``V_set`` simd_v_write
val COPY_XWRITE_TAC = COPY_WRITE_TAC ``X_set`` copy_general_write

val COPY_XDEST_TAC =
  qexists_tac `next` >>
  asm_simp_tac copy_numeric [] >>
  qmatch_goalsub_abbrev_tac `set_gpr functional_storage d expected _` >>
  qpat_x_assum `state_rel (advance _) next` mp_tac >>
  qmatch_goalsub_abbrev_tac `set_gpr functional_storage d actual _` >>
  `expected = actual` suffices_by simp[] >>
  qunabbrev_tac `expected` >>
  qunabbrev_tac `actual`

val COPY_MODEL_TAC = simp_tac copy_numeric (model_copy_defs @ copy_model_simps)
Theorem copy_signed_value[local]:
  dimindex(:α) ≤ 64 ∧ dimindex(:α) ≤ dimindex(:β) ⇒
  (i2w (elem_int F (dimindex(:α)) (w2w (v:α word))):β word) = sw2sw v
Proof
  strip_tac >>
  `word_bit (dimindex(:α) - 1) (w2w v:word64) = word_msb v` by
    (asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss ++ numSimps.ARITH_ss)
       [wordsTheory.word_msb, wordsTheory.word_bit_def, wordsTheory.w2w,
        DECIDE ``0 < (d:num) ∧ d ≤ 64 ⇒ d - 1 < 64 ∧ d - 1 < d``, wordsTheory.DIMINDEX_GT_0]) >>
  `elem_int F (dimindex(:α)) (w2w v) = w2i v` by
    (asm_simp_tac (srw_ss()) [elem_int_def, wordsTheory.w2n_w2w, wordsTheory.dimword_def,
                             integer_wordTheory.w2i_eq_w2n] >>
     Cases_on `v` >> simp[wordsTheory.word_msb_n2w_numeric] >>
     Cases_on `n < INT_MIN(:α)` >> fs[]) >>
  PURE_ASM_REWRITE_TAC [] >>
  qspec_then `w2i v` mp_tac
    (INST_TYPE [alpha |-> beta, beta |-> alpha] integer_wordTheory.sw2sw_i2w) >>
  simp[integer_wordTheory.w2i_ge, integer_wordTheory.w2i_le]
QED

val copy_extract_rules = map (fn w =>
  INST_TYPE [beta |-> lane_type w, gamma |-> ``:128``] simd_extract_low
  |> SIMP_RULE copy_value_ss []) [64,128]

val copy_elem_rules = List.concat (map (fn bits =>
  List.tabulate (128 div bits, fn k =>
    let
      val rule = INST_TYPE [alpha |-> lane_type bits, beta |-> ``:128``] simd_elem_extract
                |> INST [``k:num`` |-> numSyntax.term_of_int k]
    in
      MP rule (EQT_ELIM (SIMP_CONV copy_value_ss [] (lhand (concl rule))))
      |> SIMP_RULE copy_value_ss [wordsTheory.w2w_id] |> GSYM
    end)) copy_lane_sizes)

val copy_signed_rules = List.concat (map (fn bits =>
  map (fn w => INST_TYPE (copy_elem_widths (bits, w)) copy_signed_value
      |> SIMP_RULE copy_value_ss []) [32, 64]) [8, 16, 32])

val copy_lane_rules = map (fn w =>
  INST_TYPE [alpha |-> lane_type w] simd_put_lane_widen
  |> SIMP_RULE copy_value_ss []) copy_lane_sizes

val COPY_VALUES_TAC =
  simp_tac copy_value_ss copy_value_defs >>
  PURE_REWRITE_TAC [simd_insert_low] >>
  CONV_TAC (DEPTH_CONV aslMemLib.BFI_INTRO_CONV) >>
  PURE_REWRITE_TAC aslMemLib.insert_chains >>
  simp_tac copy_value_ss (copy_extract_rules @ copy_elem_rules @ copy_lane_rules @
    [simd_copy_replicate_def, wordsTheory.WORD_OR_CLAUSES, wordsTheory.SHIFT_ZERO,
     wordsTheory.w2w_w2w, wordsTheory.WORD_ALL_BITS, wordsTheory.w2w_id,
     AC wordsTheory.WORD_OR_ASSOC wordsTheory.WORD_OR_COMM])

val COPY_XVALUES_TAC =
  simp_tac copy_value_ss copy_value_defs >>
  simp_tac copy_value_ss (copy_extract_rules @ copy_elem_rules @ copy_signed_rules @
    [integer_wordTheory.w2w_i2w, wordsTheory.w2w_w2w,
     wordsTheory.WORD_ALL_BITS, wordsTheory.w2w_id,
     sail2_operators_mwordsTheory.sign_extend_def, sail2_operators_mwordsTheory.zero_extend_def])

val COPY_VALID_TAC = full_simp_tac copy_value_ss
  [simd_copy_ok_def, simd_copy_size_def, LET_THM]

Theorem copy_to_general[local]:
  imm4 = 5w ∨ imm4 = 7w ⇒
  asl_sim_both (SimdCopy F q F imm5 imm4 d n)
Proof
  DISCH_THEN (DISJ_CASES_THEN SUBST1_TAC) >>
  Cases_on `q` >>
  wordsLib.Cases_on_word_value `imm5` >>
  (ALL_TAC >-
   (START_CRYPTO_TAC >>
    COPY_VALID_TAC >>
    COPY_PREPARE_TAC >>
    COPY_DECODE_TAC >>
    COPY_MODEL_TAC >>
    COPY_READ_TAC >>
    COPY_XWRITE_TAC >>
    COPY_XDEST_TAC >>
    COPY_XVALUES_TAC >>
    blastLib.BBLAST_TAC))
QED

fun cases_if_free t tac (g as (_, target)) =
  if free_in t target then tac g else ALL_TAC g

Theorem copy_widened_lane_slice[local]:
  ∀h (v:α word).
    dimindex(:α) - 1 ≤ h ∧ dimindex(:α) ≤ dimindex(:β) ⇒
    (h -- 0) (w2w v:β word) = w2w v
Proof
  rpt strip_tac >>
  PURE_REWRITE_TAC [wordsTheory.WORD_BITS_EXTRACT] >>
  asm_simp_tac bool_ss [wordsTheory.word_extract_w2w, wordsTheory.EXTRACT_ALL_BITS]
QED

Theorem copy_to_vector[local]:
  (scalar ∧ q ∧ ¬op ∧ imm4 = 0w) ∨ (¬scalar ∧ op ∧ q) ∨
  (¬scalar ∧ ¬op ∧ (imm4 = 0w ∨ imm4 = 1w ∨ imm4 = 3w)) ⇒
  asl_sim_both (SimdCopy scalar q op imm5 imm4 d n)
Proof
  strip_tac >>
  gvs[] >>
  cases_if_free ``q:bool`` (Cases_on `q`) >>
  wordsLib.Cases_on_word_value `imm5` >>
  (ALL_TAC >-
   (cases_if_free ``imm4:word4`` (wordsLib.Cases_on_word_value `imm4`) >>
    (ALL_TAC >-
     (START_CRYPTO_TAC >>
      COPY_VALID_TAC >>
      COPY_PREPARE_TAC >>
      COPY_DECODE_TAC >>
      COPY_MODEL_TAC >>
      COPY_READ_TAC >>
      COPY_VWRITE_TAC >>
      COPY_VDEST_TAC >>
      COPY_VALUES_TAC >>
      simp_tac copy_value_ss (copy_insert_all_rules @
        [wordsTheory.bit_field_insert_def, simd_lane_mask_def,
         arithmeticTheory.ZERO_LESS_EQ, arithmeticTheory.SUB_0]) >>
      simp_tac copy_value_ss
        [copy_widened_lane_slice, wordsTheory.w2w_w2w,
         AC wordsTheory.WORD_OR_ASSOC wordsTheory.WORD_OR_COMM] >>
      blastLib.BBLAST_TAC))))
QED

Theorem asl_sim_simd_copy:
  asl_sim_both (SimdCopy scalar q op imm5 imm4 d n)
Proof
  Cases_on `simd_copy_ok scalar q op imm5 imm4`
  >- (Cases_on `scalar` >> Cases_on `q` >> Cases_on `op` >>
      fs[simd_copy_ok_def, LET_THM, copy_to_general, copy_to_vector] >>
      Cases_on `imm4 = 0w` >> fs[copy_to_vector] >>
      Cases_on `imm4 = 1w` >> fs[copy_to_vector] >>
      Cases_on `imm4 = 3w` >> fs[copy_to_vector] >>
      Cases_on `imm4 = 5w` >> fs[copy_to_general] >>
      Cases_on `imm4 = 7w` >> fs[copy_to_general]) >>
  simp[asl_sim_both_def, asl_sim_def, asl_sim_full_def, encode_def]
QED
