Theory aslCompleteFpsimdCopy
Ancestors aslCompleteCommon aslCompleteFpsimdRestPending aslSimSimdCopy aslSimSimdThreeExtension
Libs aslCompleteFpsimdLib aslCompleteLib wordsLib

open aslCompleteFpsimdLib aslCompleteLib arm64IsaTheory arm64AslTheory

val decoded_sim_if = mk_decoded_sim_if ()
val reduce_copy = reduce_fpsimd ``(w:word32) && 0x8f200400w = 0x0e000400w``
val classify_copy = classify_with
  (List.filter (fn tm =>
    can (wordsSyntax.dest_word_and o lhs) (if is_neg tm then dest_neg tm else tm))) 8
val pending = reject_pending [asl_fpsimd_three_extra_pending_def]

val copy_fields = ``(w:word32) && 0x8fe08400w = 0x0e000400w``
val is_copy = ``simd_copy_ok (word_bit 28 (w:word32)) (word_bit 30 w) (word_bit 29 w)
      (w2w (w >>> 16)) (w2w (w >>> 11))``
val is_extension = ``three_extension_ok (word_bit 28 (w:word32)) (word_bit 30 w) (word_bit 29 w)
      (w2w (w >>> 22)) (w2w (w >>> 11))``

Triviality copy_decodes:
  w && 0x8f200400w = 0x0e000400w ∧ w && 0x50000000w ≠ 0x10000000w ∧
  (if ^copy_fields then ^is_copy else ^is_extension) ⇒
  ∃i. decode armv9_4 w = SOME i ∧ asl_sim_full i
Proof
  Cases_on `^copy_fields` >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  PURE_REWRITE_TAC [decode_def, fpsimd_classification] >>
  classify_copy >> classify_copy >> classify_copy >> classify_copy >>
  classify_copy >> classify_copy >> classify_copy >> classify_copy >>
  classify_copy >> classify_copy >> classify_copy >> classify_copy >>
  asm_simp_tac bool_ss
    ([decoded_sim_if, encode_def, reg_fields_def, insert_field_def,
      optionTheory.option_case_def, optionTheory.SOME_11, COND_ID] @ flag_bits_at [28,29,30]) >>
  encoding_tac >>
  simp_tac bool_ss [asl_sim_simd_three_extension,
    CONJUNCT2 (REWRITE_RULE [asl_sim_both_def] (SPEC_ALL asl_sim_simd_copy))]
QED

Triviality copy_size_bounds:
  (w2n (simd_copy_size imm) < 3 ⇔ word_bit 0 imm ∨ word_bit 1 imm ∨ word_bit 2 imm) ∧
  (w2n (simd_copy_size imm) < 2 ⇔ word_bit 0 imm ∨ word_bit 1 imm) ∧
  (w2n (simd_copy_size imm) = 3 ⇔
    ¬word_bit 0 imm ∧ ¬word_bit 1 imm ∧ ¬word_bit 2 imm)
Proof
  Cases_on `word_bit 0 imm` >> Cases_on `word_bit 1 imm` >> Cases_on `word_bit 2 imm` >>
  asm_simp_tac (srw_ss()) [arm64SimdTheory.simd_copy_size_def]
QED

val copy_bits = map (fn i =>
  let val pos = numSyntax.term_of_int i
      val field = numSyntax.term_of_int (i + 16)
  in Q.prove (`word_bit ^pos (w2w ((w:word32) >>> 16) : word5) = word_bit ^field w`,
    blastLib.BBLAST_TAC)
  end) [0,1,2,3]


fun copy_layout (asms,g) =
  let
    val known = word_facts asms
    val layout = word_truth known copy_fields
    val valid = rhs (concl layout)
    val condition = if aconv valid T then is_copy else is_extension
    val simp_rules = [simd_copy_ok_def, three_extension_ok_def, LET_THM,
                      copy_size_bounds, COND_EXPAND]
    val opc = if aconv valid T then ``(w2w ((w:word32) >>> 11) : word4)``
              else ``(w2w ((w:word32) >>> 11) : word5)``
    val fields = List.mapPartial (fixed_word known) [size, opc] @ known_bits known
    val expanded = (SIMP_CONV bool_ss (fields @ simp_rules @ copy_bits @ map ASSUME known) THENC
                    aslEvalLib.EXEC) condition
    val checked = EQT_ELIM expanded
    val guarded = SIMP_CONV bool_ss [layout] ``if ^copy_fields then ^is_copy else ^is_extension``
    val admitted = EQ_MP (SYM guarded) checked
    val mask = ASSUME ``(w:word32) && 0x8f200400w = 0x0e000400w``
    val excluded = ASSUME scalar_exclusion
    val decoded = MATCH_MP copy_decodes (LIST_CONJ [mask, excluded, admitted])
  in CONTR_TAC (MP (NOT_ELIM (ASSUME (mk_neg (concl decoded)))) decoded) (asms,g) end

val complex = on_see 247 266
fun among instructions tactic (asms,g) =
  case fpsimd_see g of
    SOME see => if mem see instructions then tactic (asms,g) else ALL_TAC (asms,g)
  | NONE => ALL_TAC (asms,g)

val extensions = [783,784,857,858,859,895,896,897,898,1025]

fun umov_layout (asms,g) =
  let
    val (known,bits) = fixed_bits (word_facts asms)
    val mask = 0wx400f0000
    val q = Word.andb (bits,0wx40000000) <> 0w0
    val valid = if q then Word.andb (bits,0wxf0000) = 0wx80000
                else Word.andb (bits,0wx70000) <> 0w0
  in
    if Word.andb (known,mask) = mask andalso valid
    then copy_layout (asms,g) else ALL_TAC (asms,g)
  end

val copy_eval =
  let
    val foreach_equations = fst (Defn.tprove_no_defn
      ((sail2_monadic_combinatorsTheory.foreachE_def, sail2_monadic_combinatorsTheory.foreachE_ind),
       WF_REL_TAC `measure (LENGTH o FST)` >> rw[]))
    val overrides = computeLib.add_thms [foreach_equations, sail2_valuesAuxiliaryTheory.shl_int_rw]
    val opaque = [``CheckFPAdvSIMDEnabled64``, ``FPCR_read``, ``foreachE``, ``shl_int``]
  in reject_with_eval (computeLib.WEAK_CBV_CONV (aslEvalLib.exec_cmp_with opaque overrides)) end

val seal_undefined = seal_feature_undefined ()

Theorem asl_fpsimd_copy_rejects:
  w && 0x8f200400w = 0x0e000400w ∧
  w && 0x50000000w ≠ 0x10000000w ∧
  ¬asl_fpsimd_three_extra_pending w ∧
  ¬(∃i. decode armv9_4 w = SOME i ∧ asl_sim_full i) ∧
  SEE_ref.read_from a.regstate = -1 ∧ asl_decode_progress res ⇒
  (res,z) ∉ DecodeA64_DataProcFPSIMD pc w a
Proof
  strip_tac >>
  drule_then assume_tac undefined_not_progress >>
  unfold_fpsimd >>
  reduce_copy >> reduce_copy >> reduce_copy >> reduce_copy >>
  reduce_copy >> reduce_copy >> reduce_copy >> reduce_copy >>
  reduce_copy >> reduce_copy >> reduce_copy >> reduce_copy >>
  reduce_copy >> reduce_copy >> reduce_copy >> reduce_copy >>
  reduce_copy >> reduce_copy >> reduce_copy >> reduce_copy >>
  reduce_copy >> reduce_copy >> reduce_copy >> reduce_copy >>
  rpt split_fpsimd >>
  close_undefined >>
  TRY pending >>
  complex (split_fpsimd_bit 22 >> split_fpsimd_bit 23 >> split_fpsimd_bit 30) >>
  complex (TRY pending) >>
  on_see 247 247 (on_known_bit 30 false reject_with_exec) >>
  on_see 247 247 (on_known_bit 30 true reject_with_exec) >>
  on_see 266 266 (on_known_bit 30 false reject_with_exec) >>
  on_see 266 266 (on_known_bit 30 true reject_with_exec) >>
  among [199,200,201] (split_fpsimd_bit 30 >> split_fpsimd_bit 16) >>
  among [480,481] (split_fpsimd_bit 16) >>
  among [860,1022] (split_fpsimd_bit 30 >> split_fpsimd_bit 16) >>
  among [199,200,201] (on_known_bit 16 true copy_layout) >>
  among [199] (split_fpsimd_bit 17) >>
  among [200,201] (copy_layout ORELSE split_fpsimd_bit 17) >>
  among [480,481] (copy_layout ORELSE split_fpsimd_bit 17) >>
  among [860] (copy_layout ORELSE split_fpsimd_bit 17) >>
  among [1022] (copy_layout ORELSE split_fpsimd_bit 17) >>
  among [199] (copy_layout ORELSE split_fpsimd_bit 18) >>
  among [200,201] (copy_layout ORELSE split_fpsimd_bit 18) >>
  among [480,481] (copy_layout ORELSE split_fpsimd_bit 18) >>
  among [860] (copy_layout ORELSE split_fpsimd_bit 18) >>
  among [1022] (copy_layout ORELSE split_fpsimd_bit 18) >>
  among [199] (copy_layout ORELSE split_fpsimd_bit 19) >>
  among [200,201] (copy_layout ORELSE split_fpsimd_bit 19) >>
  among [480,481] (copy_layout ORELSE split_fpsimd_bit 19) >>
  among [860] (copy_layout ORELSE split_fpsimd_bit 19) >>
  among [1022] (copy_layout ORELSE split_fpsimd_bit 19) >>
  among [199] (copy_layout ORELSE split_fpsimd_bit 20) >>
  among [200,201] (copy_layout ORELSE split_fpsimd_bit 20) >>
  among [199] (copy_layout ORELSE copy_eval) >>
  among [200] (copy_layout ORELSE copy_eval) >>
  among [201] (copy_layout ORELSE copy_eval) >>
  among [480,481] (copy_layout ORELSE split_fpsimd_bit 20) >>
  among [480] (copy_layout ORELSE copy_eval) >>
  among [481] (copy_layout ORELSE copy_eval) >>
  among [860] (copy_layout ORELSE split_fpsimd_bit 20) >>
  among [1022] (split_fpsimd_bit 20) >>
  among [860] (on_known_bit 30 false (copy_layout ORELSE copy_eval)) >>
  among [860] (on_known_bit 30 true (copy_layout ORELSE copy_eval)) >>
  among [1022] umov_layout >>
  among [1022] (on_known_bit 30 false copy_eval) >>
  among [1022] (on_known_bit 30 true copy_eval) >>
  among extensions (split_fpsimd_bit 22 >> split_fpsimd_bit 23 >> split_fpsimd_bit 30) >>
  among [783,784] (on_known_bit 30 false (copy_layout ORELSE reject_with_exec)) >>
  among [783,784] (on_known_bit 30 true (copy_layout ORELSE reject_with_exec)) >>
  among [857,858,859,1025] (on_known_bit 30 false (copy_layout ORELSE reject_with_exec)) >>
  among [857,858,859,1025] (on_known_bit 30 true (copy_layout ORELSE reject_with_exec)) >>
  among [895,896] (on_known_bit 30 false (copy_layout ORELSE reject_with_exec)) >>
  among [895,896] (on_known_bit 30 true (copy_layout ORELSE reject_with_exec)) >>
  among [897,898] (on_known_bit 30 false (copy_layout ORELSE reject_with_exec)) >>
  among [897,898] (on_known_bit 30 true (copy_layout ORELSE reject_with_exec)) >>
  simplify_rejection >>
  seal_undefined >>
  asm_simp_tac bool_ss aslCompleteLoadStoreFeaturesLib.exception_simps
QED
