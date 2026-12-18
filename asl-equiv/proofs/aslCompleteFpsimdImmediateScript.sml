Theory aslCompleteFpsimdImmediate
Ancestors aslCompleteCommon aslCompleteFpsimdDecode aslCompleteFpsimdRestPending aslCompleteFpsimdReserved aslSimSimdImm aslSimSimdShiftImm
Libs aslCompleteFpsimdLib aslCompleteLib wordsLib

open aslStepTheory aslCompleteFpsimdLib aslCompleteLib arm64IsaTheory arm64AslTheory

val raw_immediate = ``(w:word32) && 0x8f000400w = 0x0f000400w``
val modified = ``(w:word32) && 0x9ff80c00w = 0x0f000400w``
val modified_ok = ``¬(word_bit 29 (w:word32) ∧ w && 0xf000w = 0xf000w ∧ ¬word_bit 30 w)``
val shift_ok = ``¬word_bit 23 (w:word32) ∧
  simd_shift_imm_ok (word_bit 28 w) (word_bit 30 w) (word_bit 29 w)
    (w2w (w >>> 19)) (w2w (w >>> 11))``
val reduce_immediates = reduce_fpsimd raw_immediate
val classify_immediate = classify_with
  (List.filter (fn tm =>
    can (wordsSyntax.dest_word_and o lhs) (if is_neg tm then dest_neg tm else tm))) 8
val decoded_sim_if = mk_decoded_sim_if ()

Theorem decode_fpsimd_modified_immediate:
  ^modified ∧ ^modified_ok ⇒
  ∃i. decode armv9_4 w = SOME i ∧ asl_sim_full i
Proof
  strip_tac >>
  PURE_REWRITE_TAC [decode_def, fpsimd_classification] >>
  classify_immediate >> classify_immediate >> classify_immediate >> classify_immediate >>
  classify_immediate >> classify_immediate >> classify_immediate >> classify_immediate >>
  classify_immediate >> classify_immediate >>
  simp_tac bool_ss
    ([decoded_sim_if, encode_def, reg_fields_def, insert_field_def,
      optionTheory.option_case_def, optionTheory.SOME_11, COND_ID] @ flag_bits_at [29,30]) >>
  simp_tac bool_ss
    [COND_RAND, COND_RATOR, COND_EXPAND, optionTheory.SOME_11, optionTheory.NOT_SOME_NONE,
     CONJUNCT2 (REWRITE_RULE [asl_sim_both_def] (SPEC_ALL asl_sim_simd_imm))] >>
  rpt (pop_assum mp_tac) >> blastLib.BBLAST_TAC
QED

Theorem decode_fpsimd_shift_immediate:
  ^raw_immediate ∧ ¬^modified ∧ ^shift_ok ⇒
  ∃i. decode armv9_4 w = SOME i ∧ asl_sim_full i
Proof
  strip_tac >>
  PURE_REWRITE_TAC [decode_def, fpsimd_classification] >>
  asm_simp_tac bool_ss [] >>
  classify_immediate >> classify_immediate >> classify_immediate >> classify_immediate >>
  classify_immediate >> classify_immediate >> classify_immediate >> classify_immediate >>
  classify_immediate >> classify_immediate >> classify_immediate >> classify_immediate >>
  asm_simp_tac bool_ss
    ([decoded_sim_if, encode_def, reg_fields_def, insert_field_def,
      optionTheory.option_case_def, optionTheory.SOME_11, COND_ID] @ flag_bits_at [28,29,30]) >>
  encoding_tac >>
  simp_tac bool_ss [decoded_sim_if, CONJUNCT2
    (REWRITE_RULE [asl_sim_both_def] (SPEC_ALL asl_sim_simd_shift_imm))]
QED

val pending = reject_pending [asl_fpsimd_immediate_fp_pending_def]

Triviality invalid_modified_fields:
  ^modified ∧ ¬(^modified ∧ ^modified_ok) ⇒
  w && 0xbff8fc00w = 0x2f00f400w ∧ ¬word_bit 30 w
Proof
  PURE_REWRITE_TAC [CONJ_ASSOC] >>
  blastLib.BBLAST_TAC
QED

val fields = EVERY o map split_fpsimd_bit
val immh = ``(w2w ((w:word32) >>> 19) : word4)``
val shift_opc = ``(w2w ((w:word32) >>> 11) : word5)``

fun reject_modified (asms,g) =
  let
    val known = word_facts asms
    val guard = word_implies known modified
    val excluded = List.find (can (match_term ``¬(^modified ∧ ^modified_ok)``)) asms |> valOf
    val bad = MATCH_MP invalid_modified_fields (CONJ guard (ASSUME excluded))
  in
    (strip_assume_tac bad >>
     ((fn (facts,goal) => CONTR_TAC (word_implies (word_facts facts) F) (facts,goal)) ORELSE
       reject_with_exec)) (asms,g)
  end

Triviality shift_high:
  word_bit 3 (w2w ((w:word32) >>> 19) : word4) ⇔ word_bit 22 w
Proof
  blastLib.BBLAST_TAC
QED

fun valid_shift (asms,g) =
  let
    val known = word_facts asms
    val rules = List.mapPartial (fixed_word known) [immh, shift_opc] @ known_bits known
    val excluded = List.find (can (match_term ``¬^shift_ok``)) asms |> valOf
    val local_bits = List.filter (fn tm => aconv tm ``^immh = 0w`` orelse
      aconv tm ``^immh ≠ 0w``) asms
    val th = SIMP_RULE (srw_ss()) (simd_shift_imm_ok_def :: LET_THM :: shift_high ::
      rules @ map ASSUME local_bits) (ASSUME excluded)
  in if aconv (concl th) F then CONTR_TAC th (asms,g) else NO_TAC (asms,g) end

val shift_fields =
  fields [30,22] >> ASM_CASES_TAC ``^immh = 0w``
fun split_immh n (asms,g) =
  let
    val known = word_facts asms
    val (_,bits) = fixed_bits known
    val bit22 = ``word_bit 22 (w:word32)``
    val constant = wordsSyntax.mk_n2w (numSyntax.term_of_int n, ``:4``)
    val narrow = mk_eq (immh, constant)
  in
    if Word.andb (bits, 0wx400000) <> 0w0 then
      let val high = word_implies known bit22
      in assume_tac (PROVE_HYP high (word_implies [bit22] (mk_neg narrow))) (asms,g) end
    else ASM_CASES_TAC narrow (asms,g)
  end

val split_fixed_size = fn (asms,g) =>
  if List.exists (aconv ``^immh = 0w``) asms then ALL_TAC (asms,g)
  else split_immh 1 (asms,g)
fun reject_modified_alias (asms,g) =
  if List.exists (aconv ``^immh = 0w``) asms then
    let val enabled = word_implies (word_facts asms) ``^modified ∧ ^modified_ok``
    in CONTR_TAC (MP (NOT_ELIM (ASSUME (mk_neg (concl enabled)))) enabled) (asms,g) end
  else NO_TAC (asms,g)

val reject_shift = reject_modified_alias ORELSE valid_shift ORELSE reject_with_msb 22 19
val reject_first_pass = pending ORELSE reject_shift

val fixed_point = on_see 338 341
val convert_fixed = on_see 769 772
val simple_shift = on_see 812 818
val narrow_shift = on_see 919 930
val saturating_shift = on_see 931 936
val right_shift = on_see 949 966

fun prove_retry_mask (asms,g) =
  let
    val known = word_facts asms
    val (_,bits) = fixed_bits known
    val pattern = wordsSyntax.mk_n2w
      (numSyntax.term_of_int (Word.toInt (Word.andb (bits,0wxbff8fc00))), ``:32``)
    val fixed = word_implies known ``(w:word32) && 0xbff8fc00w = ^pattern``
  in assume_tac fixed (asms,g) end

Theorem asl_fpsimd_immediate_rejects:
  ^raw_immediate ∧ w && 0x50000000w ≠ 0x10000000w ∧
  ¬(^modified ∧ ^modified_ok) ∧ ¬^shift_ok ∧ ¬asl_fpsimd_immediate_fp_pending w ∧
  ((27 >< 25) w : word3) = 7w ∧
  arm64_asl_full a ∧ SEE_ref.read_from a.regstate = -1 ∧ branch_decode_progress w res z ⇒
  (res,z) ∉ DecodeA64_DataProcFPSIMD pc w a
Proof
  strip_tac >>
  `asl_decode_progress res` by
    metis_tac[branch_decode_progress_def, asl_decode_progress_def] >>
  drule_then assume_tac undefined_not_progress >>
  unfold_fpsimd >>
  reduce_immediates >> reduce_immediates >> reduce_immediates >> reduce_immediates >>
  reduce_immediates >> reduce_immediates >> reduce_immediates >> reduce_immediates >>
  reduce_immediates >> reduce_immediates >> reduce_immediates >> reduce_immediates >>
  reduce_immediates >> reduce_immediates >> reduce_immediates >> reduce_immediates >>
  reduce_immediates >> reduce_immediates >> reduce_immediates >> reduce_immediates >>
  reduce_immediates >> reduce_immediates >> reduce_immediates >> reduce_immediates >>
  rpt split_fpsimd >>
  close_undefined >>
  on_see 82 85 reject_modified >>
  fixed_point (fields [30,22]) >>
  fixed_point (split_immh 0) >>
  fixed_point split_fixed_size >>
  on_see 338 338 reject_first_pass >>
  on_see 339 339 (on_known_bit 30 false reject_first_pass) >>
  on_see 339 339 (on_known_bit 30 true reject_first_pass) >>
  on_see 340 340 reject_first_pass >>
  on_see 341 341 (on_known_bit 30 false reject_first_pass) >>
  on_see 341 341 (on_known_bit 30 true reject_first_pass) >>
  fixed_point resolve_word_tests >>
  on_see 405 405 pending >>
  on_see 406 406 reject_modified >>
  on_see 744 745 shift_fields >>
  on_see 744 744 (on_known_bit 30 false reject_first_pass) >>
  on_see 744 744 (on_known_bit 30 true reject_first_pass) >>
  on_see 745 745 (on_known_bit 30 false reject_first_pass) >>
  on_see 745 745 (on_known_bit 30 true reject_first_pass) >>
  convert_fixed (fields [30,22]) >>
  convert_fixed (split_immh 0) >>
  convert_fixed split_fixed_size >>
  on_see 769 769 reject_first_pass >>
  on_see 770 770 (on_known_bit 30 false reject_first_pass) >>
  on_see 770 770 (on_known_bit 30 true reject_first_pass) >>
  on_see 771 771 reject_first_pass >>
  on_see 772 772 (on_known_bit 30 false reject_first_pass) >>
  on_see 772 772 (on_known_bit 30 true reject_first_pass) >>
  simple_shift shift_fields >>
  on_see 812 813 (on_known_bit 30 false reject_shift) >>
  on_see 812 813 (on_known_bit 30 true reject_shift) >>
  on_see 817 818 (on_known_bit 30 false reject_shift) >>
  on_see 817 818 (on_known_bit 30 true reject_shift) >>
  narrow_shift shift_fields >>
  on_see 919 920 (on_known_bit 30 false reject_shift) >>
  on_see 919 920 (on_known_bit 30 true reject_shift) >>
  on_see 921 922 (on_known_bit 30 false reject_shift) >>
  on_see 921 922 (on_known_bit 30 true reject_shift) >>
  on_see 923 924 (on_known_bit 30 false reject_shift) >>
  on_see 923 924 (on_known_bit 30 true reject_shift) >>
  on_see 925 926 (on_known_bit 30 false reject_shift) >>
  on_see 925 926 (on_known_bit 30 true reject_shift) >>
  on_see 927 928 (on_known_bit 30 false reject_shift) >>
  on_see 927 928 (on_known_bit 30 true reject_shift) >>
  on_see 929 930 (on_known_bit 30 false reject_shift) >>
  on_see 929 930 (on_known_bit 30 true reject_shift) >>
  saturating_shift shift_fields >>
  on_see 931 932 (on_known_bit 30 false reject_shift) >>
  on_see 931 932 (on_known_bit 30 true reject_shift) >>
  on_see 933 934 (on_known_bit 30 false reject_shift) >>
  on_see 933 934 (on_known_bit 30 true reject_shift) >>
  on_see 935 936 (on_known_bit 30 false reject_shift) >>
  on_see 935 936 (on_known_bit 30 true reject_shift) >>
  right_shift shift_fields >>
  on_see 949 950 (on_known_bit 30 false reject_shift) >>
  on_see 949 950 (on_known_bit 30 true reject_shift) >>
  on_see 951 952 (on_known_bit 30 false reject_shift) >>
  on_see 951 952 (on_known_bit 30 true reject_shift) >>
  on_see 953 954 (on_known_bit 30 false reject_shift) >>
  on_see 953 954 (on_known_bit 30 true reject_shift) >>
  on_see 955 956 (on_known_bit 30 false reject_shift) >>
  on_see 955 956 (on_known_bit 30 true reject_shift) >>
  on_see 957 958 (on_known_bit 30 false reject_shift) >>
  on_see 957 958 (on_known_bit 30 true reject_shift) >>
  on_see 959 960 (on_known_bit 30 false reject_shift) >>
  on_see 959 960 (on_known_bit 30 true reject_shift) >>
  on_see 961 962 (on_known_bit 30 false reject_shift) >>
  on_see 961 962 (on_known_bit 30 true reject_shift) >>
  on_see 963 964 (on_known_bit 30 false reject_shift) >>
  on_see 963 964 (on_known_bit 30 true reject_shift) >>
  on_see 965 966 (on_known_bit 30 false reject_shift) >>
  on_see 965 966 (on_known_bit 30 true reject_shift) >>
  on_see 967 968 shift_fields >>
  on_see 967 968 (on_known_bit 30 false reject_shift) >>
  on_see 967 968 (on_known_bit 30 true reject_shift) >>
  TRY resolve_word_tests >>
  asm_simp_tac bool_ss aslCompleteLoadStoreFeaturesLib.exception_simps >>
  strip_tac >>
  irule reject_reserved_first_pass >>
  (conj_tac >- FIRST_ASSUM ACCEPT_TAC) >>
  qexistsl_tac [`res`, `w`] >>
  prove_retry_mask >>
  asm_simp_tac (srw_ss() ++ intReduce.INT_REDUCE_ss)
    [pred_setTheory.IN_INSERT, pred_setTheory.NOT_IN_EMPTY]
QED
