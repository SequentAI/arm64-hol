Theory aslCompleteFpsimdCopy
Ancestors aslCompleteCommon aslCompleteFpsimdRestPending aslSimSimdCopy aslSimSimdThreeExtension
Libs aslCompleteFpsimdLib aslCompleteLib wordsLib

open aslCompleteFpsimdLib aslCompleteLib arm64IsaTheory arm64AslTheory

val decoded_sim_if = mk_decoded_sim_if ()
val reduce_copy = reduce_dispatch_tac 8 match_dispatch_clause (K ALL_CONV) result_set
  (mk_conj (``(w:word32) && 0x8f200400w = 0x0e000400w``, scalar_exclusion))
val classify_copy = classify_with
  (List.filter (fn tm =>
    can (wordsSyntax.dest_word_and o lhs) (if is_neg tm then dest_neg tm else tm))) 4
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
  reduce_copy >> reduce_copy >> reduce_copy >> reduce_copy >>
  reduce_copy >> reduce_copy >> reduce_copy >> reduce_copy >>
  reduce_copy >> reduce_copy >> reduce_copy >> reduce_copy >>
  reduce_copy >> reduce_copy >> reduce_copy >> reduce_copy >>
  reduce_copy >> reduce_copy >> reduce_copy >> reduce_copy >>
  reduce_copy >> reduce_copy >> reduce_copy >> reduce_copy >>
  reduce_copy >> reduce_copy >> reduce_copy >> reduce_copy >>
  reduce_copy >> reduce_copy >> reduce_copy >> reduce_copy >>
  reduce_copy >> reduce_copy >> reduce_copy >> reduce_copy >>
  reduce_copy >> reduce_copy >> reduce_copy >> reduce_copy >>
  reduce_copy >> reduce_copy >> reduce_copy >> reduce_copy >>
  reduce_copy >> reduce_copy >> reduce_copy >> reduce_copy >>
  rpt split_fpsimd >>
  close_undefined >|
  [(* SEE 75, 80, 81 *)
   pending, pending, pending,
   (* SEE 199 *)
   (split_fpsimd_bit 16 >- copy_layout >>
     split_fpsimd_bit 17 >- copy_layout >>
     split_fpsimd_bit 18 >- copy_layout >>
     split_fpsimd_bit 19 >- copy_layout >>
     split_fpsimd_bit 20 >|
     [copy_eval, copy_eval]),
   (* SEE 200 *)
   (split_fpsimd_bit 30 >|
     [split_fpsimd_bit 16 >- copy_layout >>
       split_fpsimd_bit 17 >- copy_layout >>
       split_fpsimd_bit 18 >- copy_layout >>
       split_fpsimd_bit 19 >- copy_layout >>
       split_fpsimd_bit 20 >|
       [copy_eval, copy_eval],
       split_fpsimd_bit 16 >- copy_layout >>
       split_fpsimd_bit 17 >- copy_layout >>
       split_fpsimd_bit 18 >- copy_layout >>
       split_fpsimd_bit 19 >> split_fpsimd_bit 20 >|
       [copy_eval, copy_eval, copy_eval, copy_eval]]),
   (* SEE 201 *)
   (split_fpsimd_bit 30 >|
     [split_fpsimd_bit 16 >- copy_layout >>
       split_fpsimd_bit 17 >- copy_layout >>
       split_fpsimd_bit 18 >- copy_layout >>
       split_fpsimd_bit 19 >- copy_layout >>
       split_fpsimd_bit 20 >|
       [copy_eval, copy_eval],
       split_fpsimd_bit 16 >- copy_layout >>
       split_fpsimd_bit 17 >- copy_layout >>
       split_fpsimd_bit 18 >- copy_layout >>
       split_fpsimd_bit 19 >> split_fpsimd_bit 20 >|
       [copy_eval, copy_eval, copy_eval, copy_eval]]),
   (* SEE 207, 209, 219, 221, 223 *)
   pending, pending, pending, pending, pending,
   (* SEE 225, 227, 229, 231, 233 *)
   pending, pending, pending, pending, pending,
   (* SEE 235, 237, 239, 241 *)
   pending, pending, pending, pending,
   (* SEE 247 *)
   (split_fpsimd_bit 22 >> split_fpsimd_bit 23 >> split_fpsimd_bit 30 >|
     [pending, reject_with_exec, pending, pending,
      pending, pending, reject_with_exec, reject_with_exec]),
   (* SEE 266 *)
   (split_fpsimd_bit 22 >> split_fpsimd_bit 23 >> split_fpsimd_bit 30 >|
     [pending, reject_with_exec, pending, pending,
      pending, pending, reject_with_exec, reject_with_exec]),
   (* SEE 342, 353, 355, 357, 359 *)
   pending, pending, pending, pending, pending,
   (* SEE 361, 363, 365, 367, 393 *)
   pending, pending, pending, pending, pending,
   (* SEE 395, 408, 420, 422, 428 *)
   pending, pending, pending, pending, pending,
   (* SEE 430, 467, 469, 473 *)
   pending, pending, pending, pending,
   (* SEE 480 *)
   (split_fpsimd_bit 16 >- copy_layout >>
     split_fpsimd_bit 17 >- copy_layout >>
     split_fpsimd_bit 18 >- copy_layout >>
     split_fpsimd_bit 19 >- copy_layout >>
     split_fpsimd_bit 20 >|
     [copy_eval, copy_eval]),
   (* SEE 481 *)
   (split_fpsimd_bit 16 >- copy_layout >>
     split_fpsimd_bit 17 >- copy_layout >>
     split_fpsimd_bit 18 >- copy_layout >>
     split_fpsimd_bit 19 >- copy_layout >>
     split_fpsimd_bit 20 >|
     [copy_eval, copy_eval]),
   (* SEE 783 *)
   (split_fpsimd_bit 22 >> split_fpsimd_bit 23 >> split_fpsimd_bit 30 >|
     [reject_with_exec, reject_with_exec, reject_with_exec, reject_with_exec,
      copy_layout, copy_layout, reject_with_exec, reject_with_exec]),
   (* SEE 784 *)
   (split_fpsimd_bit 22 >> split_fpsimd_bit 23 >> split_fpsimd_bit 30 >|
     [reject_with_exec, reject_with_exec, reject_with_exec, reject_with_exec,
      copy_layout, copy_layout, reject_with_exec, reject_with_exec]),
   (* SEE 857 *)
   copy_layout,
   (* SEE 858 *)
   copy_layout,
   (* SEE 859 *)
   copy_layout,
   (* SEE 860 *)
   (split_fpsimd_bit 30 >|
     [split_fpsimd_bit 16 >- copy_layout >>
       split_fpsimd_bit 17 >- copy_layout >>
       split_fpsimd_bit 18 >- copy_layout >>
       split_fpsimd_bit 19 >> split_fpsimd_bit 20 >|
       [copy_eval, copy_eval, copy_eval, copy_eval],
       split_fpsimd_bit 16 >- copy_layout >>
       split_fpsimd_bit 17 >- copy_layout >>
       split_fpsimd_bit 18 >> split_fpsimd_bit 19 >> split_fpsimd_bit 20 >|
       [copy_eval, copy_eval, copy_eval, copy_eval,
        copy_eval, copy_eval, copy_eval, copy_eval]]),
   (* SEE 895 *)
   (split_fpsimd_bit 22 >> split_fpsimd_bit 23 >|
     [reject_with_exec, copy_layout, copy_layout, reject_with_exec]),
   (* SEE 896 *)
   (split_fpsimd_bit 22 >> split_fpsimd_bit 23 >> split_fpsimd_bit 30 >|
     [reject_with_exec, reject_with_exec, copy_layout, copy_layout,
      copy_layout, copy_layout, reject_with_exec, reject_with_exec]),
   (* SEE 897 *)
   (split_fpsimd_bit 22 >> split_fpsimd_bit 23 >|
     [reject_with_exec, copy_layout, copy_layout, reject_with_exec]),
   (* SEE 898 *)
   (split_fpsimd_bit 22 >> split_fpsimd_bit 23 >> split_fpsimd_bit 30 >|
     [reject_with_exec, reject_with_exec, copy_layout, copy_layout,
      copy_layout, copy_layout, reject_with_exec, reject_with_exec]),
   (* SEE 1022 *)
   (split_fpsimd_bit 30 >|
     [split_fpsimd_bit 16 >> split_fpsimd_bit 17 >>
       split_fpsimd_bit 18 >> split_fpsimd_bit 19 >> split_fpsimd_bit 20 >>
       umov_layout >|
       [copy_eval, copy_eval, copy_eval, copy_eval, copy_eval,
        copy_eval, copy_eval, copy_eval, copy_eval, copy_eval,
        copy_eval, copy_eval, copy_eval, copy_eval, copy_eval,
        copy_eval, copy_eval, copy_eval, copy_eval, copy_eval,
        copy_eval, copy_eval, copy_eval, copy_eval, copy_eval,
        copy_eval, copy_eval, copy_eval, copy_eval, copy_eval],
      split_fpsimd_bit 16 >- copy_layout >>
      split_fpsimd_bit 17 >- copy_layout >>
      split_fpsimd_bit 18 >- copy_layout >>
      split_fpsimd_bit 19 >> split_fpsimd_bit 20 >|
      [copy_eval, copy_eval, copy_eval, copy_eval]]),
   (* SEE 1025 *)
   (split_fpsimd_bit 30 >|
     [copy_layout, copy_layout])] >>
  simplify_rejection >>
  seal_undefined >>
  asm_simp_tac bool_ss aslCompleteLoadStoreFeaturesLib.exception_simps
QED
