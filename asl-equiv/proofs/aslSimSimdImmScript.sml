Theory aslSimSimdImm
Ancestors aslSimCryptoLemmas arm64Isa arm64Asl aslLemmas aslMemLemmas
Libs aslSimCryptoLib aslMemLib wordsLib

open aslSimCryptoLib

val expand_cmp =
  aslEvalLib.exec_cmp_with [``armv9_p1$UsingAArch32``]
    (fn c => computeLib.scrub_const c aslMemLib.replicate_bits_tm
      |> computeLib.add_conv
           (aslMemLib.replicate_bits_tm, 2, aslMemLib.REPLICATE_BITS_CONV))

Theorem expanded_bit[local]:
  (case OPTION_MAP v2w
     (case (if b then B1 else B0) of
        B0 => SOME [F] | B1 => SOME [T] | BU => NONE)
   of NONE => ARB | SOME w => w) = (v2w [b] : word1)
Proof
  Cases_on `b` >> EVAL_TAC
QED

Theorem expand_byte_mask[local]:
  ∀indices (acc:word64).
    FOLDL (λa i. if word_bit i imm then a || (0xffw << (8 * i)) else a) acc indices =
    acc || FOLDR (λi a. (if word_bit i imm then 0xffw << (8 * i) else 0w) || a) 0w indices
Proof
  Induct >> simp[wordsTheory.WORD_OR_CLAUSES] >>
  rpt gen_tac >>
  Cases_on `word_bit h imm` >> simp[wordsTheory.WORD_OR_ASSOC]
QED

val EXPAND_CASES_TAC =
  wordsLib.Cases_on_word_value `cmode` >>
  full_simp_tac bool_ss [COND_CLAUSES] >>
  CONV_TAC (LHS_CONV (computeLib.WEAK_CBV_CONV expand_cmp)) >>
  ASM_REWRITE_TAC [sail2_state_monadTheory.returnS_def] >>
  CONV_TAC (LHS_CONV (computeLib.WEAK_CBV_CONV expand_cmp)) >>
  PURE_REWRITE_TAC [expanded_bit, simd_expand_imm_def, expand_byte_mask] >>
  CONV_TAC (RHS_CONV EVAL) >>
  simp[]

Theorem expand_imm[local]:
  (op ∧ cmode = 15w ⇒ UsingAArch32 () asl = returnS F asl) ⇒
  AdvSIMDExpandImm (if op then 1w else 0w) cmode imm asl =
    returnS (simd_expand_imm op cmode imm) asl
Proof
  strip_tac >>
  Cases_on `op`
  >- (Cases_on `cmode = 15w`
      >- (full_simp_tac bool_ss [] >> EXPAND_CASES_TAC >> blastLib.BBLAST_TAC)
      >- (EXPAND_CASES_TAC >> blastLib.BBLAST_TAC))
  >- (EXPAND_CASES_TAC >> blastLib.BBLAST_TAC)
QED

Theorem expand_imm_plain[local]:
  ¬(op ∧ cmode = 15w) ⇒
  AdvSIMDExpandImm (if op then 1w else 0w) cmode imm =
    returnS (simd_expand_imm op cmode imm)
Proof
  strip_tac >> ONCE_REWRITE_TAC [FUN_EQ_THM] >> gen_tac >>
  irule expand_imm >> asm_rewrite_tac []
QED

Theorem decode_imm8[local]:
  w = w2w (d:word5) || (w2w (31w && imm) << 5) || (w2w (imm >>> 5) << 16) || base ∧
  (base:word32) && 0x703e0w = 0w ⇒
  ((((((((((((((((18 >< 18) w : word1) @@
      ((17 >< 17) w : word1)) : word2) @@
      ((16 >< 16) w : word1)) : word3) @@
      ((9 >< 9) w : word1)) : word4) @@
      ((8 >< 8) w : word1)) : word5) @@
      ((7 >< 7) w : word1)) : word6) @@
      ((6 >< 6) w : word1)) : word7) @@
      ((5 >< 5) w : word1)) : word8) = imm
Proof
  strip_tac >> qpat_x_assum `w = _` SUBST1_TAC >>
  blastLib.FULL_BBLAST_TAC
QED

Theorem decode_cmode_odd[local]:
  w = w2w (d:word5) || (w2w (31w && (imm:word8)) << 5) ||
      (w2w (imm >>> 5) << 16) || (w2w (cmode:word4) << 12) || base ∧
  (base:word32) && 0x1c00w = 0x400w ⇒
  ((12 >< 10) w : word3) = if word_bit 0 cmode then 5w else 1w
Proof
  strip_tac >> qpat_x_assum `w = _` SUBST1_TAC >>
  Cases_on `word_bit 0 cmode` >> asm_rewrite_tac [] >> blastLib.FULL_BBLAST_TAC
QED

fun immediate_encoding_rule th asms =
  let
    val enc = List.find (can (match_term ``fetch functional_storage s = w``)) asms
              |> valOf |> rhs
    val rule = MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO] th) (REFL enc)
  in
    MP rule (blastLib.BBLAST_PROVE (lhand (concl rule)))
  end

fun IMM_FIELDS_TAC (goal as (asms, _)) =
  PURE_REWRITE_TAC [immediate_encoding_rule decode_imm8 asms] goal

fun IMM_ODD_TAC (goal as (asms, _)) =
  assume_tac (ASM_REWRITE_RULE (map ASSUME asms)
    (immediate_encoding_rule decode_cmode_odd asms)) goal

Theorem immediate_dispatch[local]:
  (if (subrange_vec_dec c 4 4 : word1) = 0w ∧
      (subrange_vec_dec c 1 0 : word2) = 0w then movi
   else if (subrange_vec_dec c 4 4 : word1) = 0w ∧
      (subrange_vec_dec c 1 0 : word2) = 1w then mvni
   else if (subrange_vec_dec c 4 4 : word1) = 0w ∧
      (subrange_vec_dec c 1 0 : word2) = 2w then orr
   else if (subrange_vec_dec c 4 4 : word1) = 0w ∧
      (subrange_vec_dec c 1 0 : word2) = 3w then bic
   else if (subrange_vec_dec c 4 3 : word2) = 2w ∧
      (subrange_vec_dec c 1 0 : word2) = 0w then movi
   else if (subrange_vec_dec c 4 3 : word2) = 2w ∧
      (subrange_vec_dec c 1 0 : word2) = 1w then mvni
   else if (subrange_vec_dec c 4 3 : word2) = 2w ∧
      (subrange_vec_dec c 1 0 : word2) = 2w then orr
   else if (subrange_vec_dec c 4 3 : word2) = 2w ∧
      (subrange_vec_dec c 1 0 : word2) = 3w then bic
   else if (subrange_vec_dec c 4 2 : word3) = 6w ∧
      (subrange_vec_dec c 0 0 : word1) = 0w then movi
   else if (subrange_vec_dec c 4 2 : word3) = 6w ∧
      (subrange_vec_dec c 0 0 : word1) = 1w then mvni
   else if (subrange_vec_dec c 4 1 : word4) = 14w then movi
   else if (c:word5) = 30w then movi else other) =
  if c = 31w then other
  else if w2n c < 24 ∧ word_bit 1 c then
    (if word_bit 0 c then bic else orr)
  else if w2n c < 28 ∧ word_bit 0 c then mvni else movi
Proof
  wordsLib.Cases_on_word_value `c` >> EVAL_TAC
QED

Theorem immediate_selector[local]:
  (w2n (((cmode:word4) @@ (op:word1)) : word5) < 24 ⇔ w2n cmode < 12) ∧
  (w2n ((cmode @@ op) : word5) < 28 ⇔ w2n cmode < 14) ∧
  (word_bit 1 ((cmode @@ op) : word5) ⇔ word_bit 0 cmode) ∧
  (word_bit 0 ((cmode @@ op) : word5) ⇔ op = 1w) ∧
  (((cmode @@ op) : word5) = 31w ⇔ cmode = 15w ∧ op = 1w)
Proof
  wordsLib.Cases_on_word_value `cmode` >>
  wordsLib.Cases_on_word_value `op` >>
  EVAL_TAC
QED

val imm_decode_defs =
  [armv9_p25Theory.decode_movi_advsimd_aarch64_instrs_vector_logical_def,
   armv9_p25Theory.decode_mvni_advsimd_aarch64_instrs_vector_logical_def,
   armv9_p25Theory.decode_orr_advsimd_imm_aarch64_instrs_vector_logical_def,
   armv9_p25Theory.decode_bic_advsimd_imm_aarch64_instrs_vector_logical_def]

val expand_op0 = Q.INST [`op` |-> `F`] expand_imm_plain |> SIMP_RULE bool_ss [COND_CLAUSES]

val imm_cmp =
  aslEvalLib.exec_cmp_with
    (``armv9_p3$AdvSIMDExpandImm`` :: map crypto_equation_head imm_decode_defs)
    (fn c => computeLib.scrub_const c aslMemLib.replicate_bits_tm
      |> computeLib.add_conv
           (aslMemLib.replicate_bits_tm, 2, aslMemLib.REPLICATE_BITS_CONV)
      |> computeLib.add_thms
           (expand_op0 ::
           map (PURE_REWRITE_RULE [immediate_dispatch, LET_THM]) imm_decode_defs @
           [immediate_selector, Num_ABS_31_w2n, vreg_index_lt, vreg_index_nonneg,
            listTheory.LENGTH_LUPDATE, LUPDATE_LUPDATE_same, EL_LUPDATE_same,
            combinTheory.I_THM, integer_wordTheory.i2w_pos]))

val IMM_STEP_TAC = Lib.with_flag (aslEvalLib.exec_compset, imm_cmp) STEP_TAC

fun IMM_DECODE_TAC (goal as (asms, _)) =
  let
    val field =
      List.find (can (match_term ``((12 >< 10) (w:word32) : word3) = value``)) asms
      |> valOf |> ASSUME
  in
    Lib.with_flag (aslEvalLib.field_cache, field :: !aslEvalLib.field_cache) IMM_STEP_TAC goal
  end

val IMMEDIATE_OP_TAC =
  asm_simp_tac (bool_ss ++ wordsLib.WORD_GROUND_ss)
    [sail2_operators_mwordsTheory.concat_vec_def, immediate_selector,
     GSYM arithmeticTheory.NOT_LESS]

Theorem imm_narrow[local]:
  (w2w x : word128) && w2w (¬0w : word64) = w2w (x:word64) ∧
  ((old:word128) || w2w x) && w2w (¬0w : word64) =
    w2w ((w2w old : word64) || x) ∧
  ¬(w2w x : word128) && w2w (¬0w : word64) = w2w (¬x) ∧
  (old && ¬w2w x) && w2w (¬0w : word64) =
    w2w ((w2w old : word64) && ¬x)
Proof
  blastLib.BBLAST_TAC
QED

val CLOSE_IMM_WRITE_TAC =
  asm_simp_tac bool_ss [Num_ABS_31_w2n, vreg_index_cond, listTheory.LENGTH_LUPDATE,
                        LUPDATE_LUPDATE_same, combinTheory.I_THM, combinTheory.UPDATE_EQ,
                        integer_wordTheory.i2w_pos] >>
  FINISH_VREG_TAC >>
  CRYPTO_VALUE_TAC [EL_LUPDATE_same, vreg_index_lt]

Theorem imm_full_mask[local]:
  (x:word128) && 0xffffffffffffffffffffffffffffffffw = x
Proof
  blastLib.BBLAST_TAC
QED

val imm_narrow_mask = REWRITE_RULE [EVAL ``w2w (¬0w : word64) : word128``] imm_narrow

val IMM_VALUE_TAC =
  REWRITE_TAC [w2w_vreg_low] >>
  CONV_TAC (DEPTH_CONV aslMemLib.VREG_ZEXT_CONV) >>
  VREG_VALUE_TAC >>
  CRYPTO_VALUE_TAC [simd_imm_value_def, GSYM w2w_vreg_low,
                    aslMemLib.extract_w2w_64_128, LET_THM,
                    imm_narrow_mask, imm_full_mask, GSYM arithmeticTheory.NOT_LESS,
                    AC wordsTheory.WORD_OR_ASSOC wordsTheory.WORD_OR_COMM]

Theorem expand_imm_op1[local]:
  cmode ≠ 15w ⇒ AdvSIMDExpandImm 1w cmode imm =
    returnS (simd_expand_imm T cmode imm)
Proof
  strip_tac >>
  MP_TAC (Q.INST [`op` |-> `T`] expand_imm_plain) >>
  asm_simp_tac bool_ss []
QED

Theorem asl_sim_imm_op0[local]:
  asl_sim_both (SimdImm q F cmode imm d)
Proof
  Cases_on `q` >>
  START_CRYPTO_TAC >>
  imp_res_tac state_rel_vreg64 >>
  RULE_ASSUM_TAC (REWRITE_RULE [Num_ABS_31_w2n]) >>
  Cases_on `12 ≤ w2n (cmode:word4)` >>
  Cases_on `word_bit 0 cmode` >>
  IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >>
  IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >>
  IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >>
  IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >>
  IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >>
  IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >>
  IMMEDIATE_OP_TAC >>
  IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >>
  IMM_FIELDS_TAC >>
  REWRITE_TAC [expand_op0] >>
  IMMEDIATE_OP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  CLOSE_IMM_WRITE_TAC >>
  IMM_VALUE_TAC
QED

val IMM_OP1_MODE_TAC =
  Cases_on `12 ≤ w2n (cmode:word4)` THENL
  [Cases_on `w2n cmode < 14`,
   SUBGOAL_THEN ``w2n (cmode:word4) < 14`` ASSUME_TAC THENL [decide_tac, ALL_TAC]]

Theorem asl_sim_imm_op1[local]:
  cmode ≠ 15w ⇒ asl_sim_both (SimdImm q T cmode imm d)
Proof
  strip_tac >> Cases_on `q` >>
  START_CRYPTO_TAC >>
  imp_res_tac state_rel_vreg64 >>
  RULE_ASSUM_TAC (REWRITE_RULE [Num_ABS_31_w2n]) >>
  Cases_on `word_bit 0 cmode` >>
  IMM_ODD_TAC >>
  IMM_DECODE_TAC >> IMM_DECODE_TAC >> IMM_DECODE_TAC >> IMM_DECODE_TAC >>
  IMM_DECODE_TAC >> IMM_DECODE_TAC >> IMM_DECODE_TAC >> IMM_DECODE_TAC >>
  IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >>
  IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >>
  IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >>
  IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >>
  IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >>
  IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >>
  IMMEDIATE_OP_TAC >>
  IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >>
  IMM_FIELDS_TAC >>
  CHANGED_TAC (ASM_SIMP_TAC bool_ss [expand_imm_op1]) >>
  IMM_OP1_MODE_TAC >>
  IMMEDIATE_OP_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  CLOSE_IMM_WRITE_TAC >>
  IMM_VALUE_TAC >>
  blastLib.BBLAST_TAC
QED

Theorem asl_sim_imm_double[local]:
  asl_sim_both (SimdImm T T 15w imm d)
Proof
  START_CRYPTO_TAC >>
  IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >>
  IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >>
  IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >>
  IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >> IMM_STEP_TAC >>
  IMM_FIELDS_TAC >>
  NORMALIZE_VREG_TAC >>
  CONV_TAC aslEvalLib.FIELDS_CONV >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  Cases_on `ARB:bool` >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  STEP_TAC >> STEP_TAC >> STEP_TAC >> STEP_TAC >>
  CLOSE_IMM_WRITE_TAC >>
  CRYPTO_VALUE_TAC [simd_imm_value_def, LET_THM, imm_full_mask] >>
  VREG_VALUE_TAC >>
  PURE_REWRITE_TAC [expanded_bit, simd_expand_imm_def] >>
  CONV_TAC EVAL >>
  blastLib.BBLAST_TAC
QED

Theorem asl_sim_simd_imm:
  asl_sim_both (SimdImm q op cmode imm d)
Proof
  Cases_on `op` >>
  simp[asl_sim_imm_op0] >>
  Cases_on `cmode = 15w` >>
  simp[asl_sim_imm_op1] >>
  Cases_on `q` >>
  simp[asl_sim_imm_double, asl_sim_both_def, asl_sim_def, asl_sim_full_def, encode_def]
QED
