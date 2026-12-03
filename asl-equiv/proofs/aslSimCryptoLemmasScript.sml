Theory aslSimCryptoLemmas
Ancestors aslStep aslMemLemmas arm64Crypto arm64Isa arm64Asl
Libs aslEvalLib wordsLib

Theorem no_host_guard:
  ¬word_bit 34 (h:word64) ⇒
  ((((34 >< 34) h : word1) @@ ((27 >< 27) h : word1)) : word2) ≠ 3w
Proof
  blastLib.BBLAST_TAC
QED

Theorem crypto_nonsecure_bit:
  word_bit 0 (w:word64) ⇒ ((0 >< 0) w : word1) = 1w
Proof
  blastLib.BBLAST_TAC
QED

Theorem crypto_vreg_index:
  LENGTH (zs:'a list) = 32 ⇒
  (if &LENGTH zs - 1 - &w2n (r:word5) < 0i then 0
   else Num (ABS (&LENGTH zs - 1 - &w2n r))) = 31 - w2n r
Proof
  strip_tac >>
  asm_simp_tac (srw_ss() ++ intSimps.INT_REDUCE_ss)
    [aslLemmasTheory.Num_ABS_31_w2n, vreg_index_nonneg]
QED

Theorem crypto_vreg_read:
  state_rel s asl ⇒
  LENGTH (asl.regstate.vector_32_bitvector_2048_reg "_Z") = 32 ∧
  ∀r:word5. (127 >< 0)
     (EL (31 - w2n r) (asl.regstate.vector_32_bitvector_2048_reg "_Z")) : word128 =
     s.vregs r
Proof
  simp[state_rel_def, vreg_rel_words, w2w_vreg_low, armv9_typesTheory.Z_ref_def]
QED

Theorem crypto_vreg_read32:
  state_rel s asl ⇒
  ∀r:word5. (31 >< 0)
     (EL (31 - w2n r) (asl.regstate.vector_32_bitvector_2048_reg "_Z")) : word32 =
     w2w (s.vregs r)
Proof
  strip_tac >>
  drule crypto_vreg_read >> strip_tac >>
  gen_tac >> first_x_assum (qspec_then `r` (mp_tac o AP_TERM ``w2w : word128 -> word32``)) >>
  `∀w:2048 word. (w2w ((127 >< 0) w : word128) : word32) = (31 >< 0) w`
    by srw_tac [wordsLib.WORD_BIT_EQ_ss] [] >>
  simp[]
QED

Theorem crypto_write128:
  (w2w (word_modify (λi. COND (i ≤ 127) ((v:word128) ' i))
     (z:2048 word)) : word128) = v
Proof
  srw_tac [fcpLib.FCP_ss, numSimps.ARITH_ss]
    [wordsTheory.w2w, wordsTheory.word_modify_def]
QED

Theorem crypto_reg_bound:
  (0:int) ≤ &w2n (d:word5) ∧ &w2n d ≤ 31
Proof
  Cases_on `d` >> full_simp_tac (srw_ss () ++ wordsLib.SIZES_ss) [integerTheory.INT_LE] >> decide_tac
QED

Theorem crypto_lane_extract:
  ((127 >< 64) (v:word128) : word64) = lane64 1 v ∧
  ((63 >< 0) v : word64) = lane64 0 v ∧
  ((127 >< 96) v : word32) = lane32 3 v ∧
  ((95 >< 64) v : word32) = lane32 2 v ∧
  ((63 >< 32) v : word32) = lane32 1 v ∧
  ((31 >< 0) v : word32) = lane32 0 v
Proof
  simp[lane32_def, lane64_def] >> blastLib.BBLAST_TAC
QED

Theorem crypto_concat_lanes:
  (((hi:word64) @@ (lo:word64)) : word128) = lanes64 lo hi
Proof
  simp[lanes64_def] >> blastLib.BBLAST_TAC
QED

Theorem crypto_insert_lanes32:
  word_modify (λi. COND (96 ≤ i ∧ i ≤ 127) ((d:word32) ' (i - 96)))
    (word_modify (λi. COND (64 ≤ i ∧ i ≤ 95) ((c:word32) ' (i - 64)))
      (word_modify (λi. COND (32 ≤ i ∧ i ≤ 63) ((b:word32) ' (i - 32)))
        (word_modify (λi. COND (i ≤ 31) ((a:word32) ' i)) (x:word128)))) =
  lanes32 a b c d
Proof
  mp_tac (Q.SPECL [`d`, `c`, `b`, `a`, `x`]
    (Q.GENL [`b3`, `b2`, `b1`, `b0`, `x`] insert_chain_32_4)) >>
  simp[lanes32_def, wordsTheory.bit_field_insert_def]
QED

Theorem crypto_insert_lanes64:
  word_modify (λi. COND (64 ≤ i ∧ i ≤ 127) ((h:word64) ' (i - 64)))
    (word_modify (λi. COND (i ≤ 63) ((l:word64) ' i)) (x:word128)) = lanes64 l h
Proof
  mp_tac (Q.SPECL [`h`, `l`, `x`]
    (Q.GENL [`b1`, `b0`, `x`] insert_chain_64_2)) >>
  simp[lanes64_def, wordsTheory.bit_field_insert_def]
QED

Theorem crypto_concat_shift32:
  (((31 >< 0) (n:word128) : word32) @@
   ((127 >< 32) (d:word128) : 96 word)) = (n << 96) || (d >>> 32)
Proof
  blastLib.BBLAST_TAC
QED

Theorem crypto_extract_insert:
  h < dimindex(:'a) ∧ h + 1 = l + dimindex(:'b) ⇒
  ((h >< l) (word_modify (λi. COND (l ≤ i ∧ i ≤ h) ((b:'b word) ' (i - l)))
     (x:'a word)) : 'b word) = b
Proof
  strip_tac >>
  srw_tac [fcpLib.FCP_ss, numSimps.ARITH_ss]
    [wordsTheory.word_extract_def, wordsTheory.w2w, wordsTheory.word_bits_def,
     wordsTheory.word_modify_def]
QED

Theorem crypto_extract_disjoint:
  (h < base ∨ top < l) ⇒
  ((h >< l) (word_modify (λi. COND (base ≤ i ∧ i ≤ top) (f i))
     (x:'a word)) : 'b word) = (h >< l) x
Proof
  strip_tac >>
  srw_tac [fcpLib.FCP_ss, numSimps.ARITH_ss]
    [wordsTheory.word_extract_def, wordsTheory.w2w, wordsTheory.word_bits_def,
     wordsTheory.word_modify_def] >>
  Cases_on `i < dimindex(:α)` >>
  fs[fcpTheory.FCP_BETA] >>
  Cases_on `i + l < dimindex(:α)` >>
  fs[fcpTheory.FCP_BETA, arithmeticTheory.NOT_LESS, wordsTheory.DIMINDEX_GT_0] >>
  Cases_on `i + l ≤ h` >> fs[] >>
  `¬(base ≤ i + l ∧ i + l ≤ top)` by decide_tac >>
  simp[]
QED

Theorem crypto_extract_disjoint_low:
  k < l ⇒
  ((h >< l) (word_modify (λi. COND (i ≤ k) (f i)) (x:'a word)) : 'b word) = (h >< l) x
Proof
  strip_tac >>
  mp_tac (Q.INST [`base` |-> `0`, `top` |-> `k`] crypto_extract_disjoint) >>
  simp[]
QED

Theorem crypto_concat_lanes32:
  (((((d:word32) @@ (c:word32)) : word64) @@ (b:word32)) : 96 word) @@ (a:word32) =
  lanes32 a b c d
Proof
  simp[lanes32_def] >> blastLib.BBLAST_TAC
QED

Theorem crypto_shift7_lane64:
  (0w : 7 word) @@ ((127 >< 71) (d:word128) : 57 word) = lane64 1 d >>> 7 ∧
  (0w : 7 word) @@ ((63 >< 7) d : 57 word) = lane64 0 d >>> 7
Proof
  simp[lane64_def] >> blastLib.BBLAST_TAC
QED

Theorem crypto_read_lanes32:
  lane32 0 (lanes32 a b c d) = a ∧ lane32 1 (lanes32 a b c d) = b ∧
  lane32 2 (lanes32 a b c d) = c ∧ lane32 3 (lanes32 a b c d) = d
Proof
  simp[lane32_def, lanes32_def] >> blastLib.BBLAST_TAC
QED

Theorem crypto_lane32_xor:
  lane32 i (x ?? y) = lane32 i x ?? lane32 i y
Proof
  srw_tac [wordsLib.WORD_BIT_EQ_ss] [lane32_def]
QED

Theorem crypto_lane32_shift:
  lane32 0 (x >>> 32) = lane32 1 x ∧ lane32 1 (x >>> 32) = lane32 2 x ∧
  lane32 2 (x >>> 32) = lane32 3 x ∧ lane32 3 (x >>> 32) = 0w
Proof
  simp[lane32_def] >> blastLib.BBLAST_TAC
QED

Theorem crypto_advance_rel:
  state_rel s asl ∧ (w2w z : word128) = v ⇒
  state_rel (advance (s with vregs := functional_storage.put_vec d v s.vregs))
    (asl with regstate := asl.regstate with
      <| bitvector_64_reg := asl.regstate.bitvector_64_reg⦇"_PC" ↦ s.pc + 4w⦈;
         bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
         int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈;
         vector_32_bitvector_2048_reg :=
           asl.regstate.vector_32_bitvector_2048_reg⦇"_Z" ↦
             LUPDATE z (31 - w2n d) (asl.regstate.vector_32_bitvector_2048_reg "_Z")⦈ |>)
Proof
  strip_tac >>
  fs (vreg_rel_words :: listTheory.LENGTH_LUPDATE ::
      List.filter (fn th => not (aconv (concl th) (concl vreg_rel_def))) aslEvalLib.rel_simps) >>
  rw[listTheory.EL_LUPDATE, vreg_index_lt, vreg_index_eq]
QED

Theorem crypto_advance_ok:
  arm64_asl_ok
    (asl with regstate := asl.regstate with
      <| bitvector_64_reg := asl.regstate.bitvector_64_reg⦇"_PC" ↦ s.pc + 4w⦈;
         bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
         int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈;
         vector_32_bitvector_2048_reg :=
           asl.regstate.vector_32_bitvector_2048_reg⦇"_Z" ↦
             LUPDATE z (31 - w2n d) (asl.regstate.vector_32_bitvector_2048_reg "_Z")⦈ |>) ⇔
  arm64_asl_ok asl
Proof
  simp aslEvalLib.rel_simps
QED

Theorem crypto_advance_full:
  arm64_asl_full
    (asl with regstate := asl.regstate with
      <| bitvector_64_reg := asl.regstate.bitvector_64_reg⦇"_PC" ↦ s.pc + 4w⦈;
         bool_reg := asl.regstate.bool_reg⦇"__BranchTaken" ↦ F⦈;
         int_reg := asl.regstate.int_reg⦇"SEE" ↦ see⦈;
         vector_32_bitvector_2048_reg :=
           asl.regstate.vector_32_bitvector_2048_reg⦇"_Z" ↦
             LUPDATE z (31 - w2n d) (asl.regstate.vector_32_bitvector_2048_reg "_Z")⦈ |>) ⇔
  arm64_asl_full asl
Proof
  simp aslEvalLib.rel_simps
QED
