structure aslSimSimdLib =
struct

open HolKernel boolLib bossLib
open arm64AslTheory aslSimSimdVecTheory aslSimSimdLanesTheory aslSimCryptoLib

val numeric_ss = bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss ++ intReduce.INT_REDUCE_ss
val value_ss = numeric_ss ++ wordsLib.WORD_GROUND_ss ++ numSimps.SUC_FILTER_ss
val word_type = fcpSyntax.mk_int_numeric_type

fun at_width th w =
  INST_TYPE [alpha |-> word_type w] th |> SIMP_RULE numeric_ss []

fun at_widths th (w, total) =
  INST_TYPE [alpha |-> word_type w, beta |-> word_type total] th
  |> SIMP_RULE numeric_ss []

val lane_widths = [8, 16, 32, 64]

val bind_simps =
  [sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def,
   pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY,
   pairTheory.pair_case_def, sail2_state_monadTheory.state_result_case_def,
   pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY,
   pred_setTheory.UNION_EMPTY]

fun relate_state asms =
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

fun WRITE_TAC (g as (asms, target)) =
  let
    val (rel, prof) = relate_state asms
    val pattern = ``V_set (&w2n (d:word5)) size (v:α word)
      (asl with regstate := asl.regstate with
        <|bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
          int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈|>)``
    val write = find_term (can (match_term pattern)) target
    val (terms, types) = match_term pattern write
    val rule = INST terms (INST_TYPE types simd_v_write)
    val width_ok = EQT_ELIM (SIMP_CONV numeric_ss [] (rand (rand (lhand (concl rule)))))
    fun frame proof template =
      EQ_MP (SYM (REWRITE_CONV [simd_update_qc_frame] template
                   handle UNCHANGED => REFL template)) proof
    val (rel_term, (prof_term, _)) = (I ## dest_conj) (dest_conj (lhand (concl rule)))
    val effect = MP rule (CONJ (frame rel rel_term) (CONJ (frame prof prof_term) width_ok))
      |> SIMP_RULE numeric_ss (sail2_state_monadTheory.seqS_def :: simd_update_qc_frame :: bind_simps)
  in
    STRIP_ASSUME_TAC effect g
  end

val START_TAC =
  START_CRYPTO_TAC >>
  qpat_x_assum `fetch _ _ = _` (PURE_REWRITE_TAC o single) >>
  PURE_REWRITE_TAC [sail2_state_monadTheory.seqS_def] >>
  PURE_ONCE_REWRITE_TAC [sail2_state_monadTheory.bindS_def]

val CHECK_VALUE_TAC =
  qexists_tac `next` >>
  asm_simp_tac numeric_ss [] >>
  qmatch_goalsub_abbrev_tac `functional_storage.put_vec d expected _` >>
  qpat_x_assum `state_rel (advance _) next` mp_tac >>
  qmatch_goalsub_abbrev_tac `functional_storage.put_vec d actual _` >>
  `expected = actual` suffices_by simp[] >>
  qunabbrev_tac `expected` >>
  qunabbrev_tac `actual` >>
  POP_ASSUM_LIST (K ALL_TAC)

val lane_inserts = map (at_width simd_put_lane_widen) lane_widths
val lane_ints = map (fn w =>
  at_width elem_int_word w |> SIMP_RULE numeric_ss [wordsTheory.w2w_id]) lane_widths

val lane_extracts = List.concat (map (fn w =>
  List.tabulate (128 div w, fn k =>
    INST [``k:num`` |-> numSyntax.term_of_int k]
      (INST_TYPE [alpha |-> word_type w, beta |-> ``:128``] simd_elem_extract)
    |> SIMP_RULE numeric_ss [wordsTheory.w2w_id] |> GSYM)) lane_widths)

val high_extracts = List.concat (map (fn w =>
  List.concat (List.tabulate (64 div w, fn k =>
    let
      val lo = numSyntax.term_of_int (k * w)
      val hi = numSyntax.term_of_int ((k + 1) * w - 1)
      val high_lo = numSyntax.term_of_int (64 + k * w)
      val high_hi = numSyntax.term_of_int (64 + (k + 1) * w - 1)
      val ty = word_type w
      val field = wordsSyntax.mk_word_extract (high_hi, high_lo, ``v:word128``, ty)
    in
      [blastLib.BBLAST_PROVE
         (mk_eq (wordsSyntax.mk_word_extract (hi, lo, ``(v:word128) >>> 64``, ty), field)),
       blastLib.BBLAST_PROVE
         (mk_eq (wordsSyntax.mk_word_extract (hi, lo, ``((127 >< 64) (v:word128)):word64``, ty),
                 field))]
    end))) lane_widths)

end
