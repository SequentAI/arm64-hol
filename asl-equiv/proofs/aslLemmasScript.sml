(* Word-level equations for the specification's integer and bit-list
   arithmetic, used in place of their definitions in evaluation. *)
Theory aslLemmas
Ancestors arm64Asl arm64Isa arm64Crypto arm64Simd integer_word bitstring bit list arithmetic intreal real
Libs wordsLib intLib

Theorem bools_of_nat_aux_genlist:
  ∀k x acc.
    bools_of_nat_aux (&k) x acc = GENLIST (λi. BIT (k - 1 - i) x) k ++ acc
Proof
  Induct >> simp[Once sail2_valuesAuxiliaryTheory.bools_of_nat_aux_rw] >>
  rpt gen_tac >>
  `¬(&SUC k ≤ 0 : int) ∧ &SUC k - 1 = &k : int` by intLib.ARITH_TAC >>
  simp[GENLIST, SNOC_APPEND, GENLIST_FUN_EQ, BIT_DEF] >> rw[] >>
  `k - i = SUC (k - (i + 1))` by decide_tac >>
  simp[EXP, DIV_DIV_DIV_MULT]
QED

Theorem bools_of_nat_w2v:
  bools_of_nat (&dimindex(:α)) x = w2v (n2w x : α word)
Proof
  simp[sail2_valuesTheory.bools_of_nat_def, bools_of_nat_aux_genlist, w2v_def,
       GENLIST_FUN_EQ, wordsTheory.word_index]
QED

Theorem integer_subrange_nat:
  integer_subrange (&n) (&dimindex(:α) - 1) 0 : α word = n2w n
Proof
  `&dimindex(:α) - 1 - 0 + 1 = &dimindex(:α) : int ∧
   0 + &dimindex(:α) - 1 = &dimindex(:α) - 1 : int ∧
   &dimindex(:α) - 1 + 1 = &dimindex(:α) : int ∧
   &dimindex(:α) - 1 - (&dimindex(:α) - 1) = 0 : int`
    by intLib.ARITH_TAC >>
  simp[armv9_p1Theory.integer_subrange_def, sail2_operators_mwordsTheory.get_slice_int_def,
       sail2_operatorsTheory.get_slice_int_bv_def,
       sail2_valuesTheory.instance_Sail2_values_Bitvector_Machine_word_mword_dict_def,
       sail2_valuesTheory.bools_of_int_def, sail2_valuesTheory.subrange_list_def,
       sail2_valuesTheory.subrange_list_dec_def, sail2_valuesTheory.subrange_list_inc_def,
       bools_of_nat_w2v, length_w2v, v2w_w2v, integerTheory.int_ge,
       sail2_valuesTheory.nat_of_int_def] >>
  simp[TAKE_LENGTH_TOO_LONG, length_w2v, v2w_w2v]
QED

Theorem add_with_carry_overflow:
  ∀x y b. SND (SND (add_with_carry (x:α word, y, b))) ⇔
  w2i (FST (add_with_carry (x, y, b))) ≠ w2i x + w2i y + (if b then 1 else 0)
Proof
  rpt gen_tac >>
  qspec_then `x` (qx_choose_then `a` strip_assume_tac) wordsTheory.ranged_word_nchotomy >>
  qspec_then `y` (qx_choose_then `c` strip_assume_tac) wordsTheory.ranged_word_nchotomy >>
  rpt BasicProvers.VAR_EQ_TAC >>
  `dimword(:α) = 2 * INT_MIN(:α) ∧ 0 < INT_MIN(:α)`
    by simp[wordsTheory.dimword_IS_TWICE_INT_MIN] >>
  qabbrev_tac `u = a + c + if b then 1 else 0` >>
  `u MOD dimword(:α) = if u < dimword(:α) then u else u - dimword(:α)`
    by (rw[LESS_MOD] >> irule MOD_UNIQUE >> qexists_tac `1` >>
        unabbrev_all_tac >> Cases_on `b` >> gs[]) >>
  simp[wordsTheory.add_with_carry_def, w2i_eq_w2n, wordsTheory.word_msb_n2w_numeric] >>
  unabbrev_all_tac >> Cases_on `b` >> gs[] >> rw[] >>
  qpat_x_assum `_ MOD _ = _` kall_tac >> intLib.ARITH_TAC
QED

Definition flags_word_def:
  flags_word (n, z, c, v) = v2w [n; z; c; v] : 4 word
End

Theorem word1_cases[local]:
  ∀w:1 word. w = 0w ∨ w = 1w
Proof
  blastLib.BBLAST_TAC
QED

Theorem word1_flag:
  ((n2w (l2n 2 (bitify [] [b])) : word1) = 1w ⇔ b) ∧
  ((v2w [b] : word1) = 1w ⇔ b)
Proof
  Cases_on `b` >> EVAL_TAC
QED

Theorem condition_holds_flags:
  condition_holds cond
    ((n2w (l2n 2 (bitify [] [FST ccflags])) : word1) = 1w,
     (n2w (l2n 2 (bitify [] [FST (SND ccflags)])) : word1) = 1w,
     (n2w (l2n 2 (bitify [] [FST (SND (SND ccflags))])) : word1) = 1w,
     (n2w (l2n 2 (bitify [] [SND (SND (SND ccflags))])) : word1) = 1w) ⇔
  condition_holds cond ccflags
Proof
  PairCases_on `ccflags` >> simp[word1_flag]
QED

(* Sail indexes from the high end of a bit list. Keep in-range reads on
   words, and retain the list's behavior on the other indices. *)
Theorem access_vec_dec_word[local]:
  access_vec_dec (w : α word) i =
  if nat_of_int (&dimindex(:α) - 1 - i) < dimindex(:α) then
    bitU_of_bool (w ' (dimindex(:α) - 1 - nat_of_int (&dimindex(:α) - 1 - i)))
  else EL (nat_of_int (&dimindex(:α) - 1 - i)) (MAP bitU_of_bool (w2v w))
Proof
  simp[sail2_operators_mwordsTheory.access_vec_dec_def, sail2_valuesTheory.access_bv_dec_def,
       sail2_valuesTheory.access_list_def, sail2_valuesTheory.access_list_dec_def,
       sail2_valuesTheory.access_list_inc_def,
       sail2_valuesTheory.instance_Sail2_values_Bitvector_Machine_word_mword_dict_def,
       length_w2v] >>
  IF_CASES_TAC >> simp[EL_MAP, el_w2v, length_w2v]
QED

Theorem execute_test_branch_word =
  PURE_REWRITE_RULE [LET_THM, access_vec_dec_word]
    armv9_p31Theory.execute_aarch64_instrs_branch_conditional_test_def

Theorem vec_of_bits_msb:
  vec_of_bits [access_vec_dec (w:α word) (&dimindex(:α) - 1)] : 1 word =
  v2w [word_msb w]
Proof
  `&dimindex(:α) - 1 - (&dimindex(:α) - 1) = 0 : int` by intLib.ARITH_TAC >>
  `w2v w ≠ [] ∧ HD (w2v w) = w ' (dimindex(:α) - 1)`
    by simp[w2v_def, HD_GENLIST_COR, GENLIST_EQ_NIL] >>
  simp[rich_listTheory.MAP_HD, sail2_operators_mwordsTheory.vec_of_bits_def,
       sail2_operators_mwordsTheory.access_vec_dec_def,
       sail2_valuesTheory.access_bv_dec_def, sail2_valuesTheory.access_list_def,
       sail2_valuesTheory.access_list_dec_def, sail2_valuesTheory.access_list_inc_def,
       sail2_valuesTheory.of_bits_failwith_def, sail2_valuesTheory.maybe_failwith_def,
       sail2_valuesTheory.instance_Sail2_values_Bitvector_Machine_word_mword_dict_def,
       sail2_valuesTheory.nat_of_int_def, length_w2v, EL_MAP, el_w2v, wordsTheory.word_msb_def] >>
  Cases_on `w ' (dimindex(:α) - 1)` >>
  simp[sail2_valuesTheory.bitU_of_bool_def, sail2_valuesTheory.bool_of_bitU_def,
       sail2_valuesTheory.just_list_def]
QED

Theorem concat_flags[local]:
  concat_vec (concat_vec (concat_vec (v2w [a] : 1 word) (b : 1 word) : 2 word)
                (c : 1 word) : 3 word) (d : 1 word) : 4 word =
  v2w [a; b = 1w; c = 1w; d = 1w]
Proof
  simp[sail2_operators_mwordsTheory.concat_vec_def] >>
  Cases_on `a` >>
  qspec_then `b` strip_assume_tac word1_cases >>
  qspec_then `c` strip_assume_tac word1_cases >>
  qspec_then `d` strip_assume_tac word1_cases >>
  rw[] >> EVAL_TAC
QED

Theorem AddWithCarry_add_with_carry:
  AddWithCarry (x:α word) y (c:1 word) =
    (FST (add_with_carry (x, y, c = 1w)),
     flags_word (result_flags (add_with_carry (x, y, c = 1w))))
Proof
  qspecl_then [`x`, `y`, `c = 1w`] mp_tac add_with_carry_overflow >>
  qspec_then `c` strip_assume_tac word1_cases >> gvs[] >>
  simp[armv9_p3Theory.AddWithCarry_def, lemTheory.w2ui_def, wordsTheory.word_len_def,
       integerTheory.INT_ADD, integer_subrange_nat, vec_of_bits_msb,
       armv9_p1Theory.IsZero_def, sail2_operators_mwordsTheory.zeros_def, concat_flags,
       wordsTheory.add_with_carry_def, arm64IsaTheory.result_flags_def, flags_word_def] >>
  rw[]
QED

(* The specification reads and writes general-purpose registers through a
   choice among the 31 of them; these state that choice for an arbitrary
   register number. *)

(* Proves ∀k. k < c ⇒ P k by proving each instance with c. *)
fun bounded_forall_conv c t =
  (numLib.BOUNDED_FORALL_CONV c THENC
   TRY_CONV (RAND_CONV (bounded_forall_conv c))) t

val register_conv = SIMP_CONV bool_ss [FUN_EQ_THM] THENC EVAL

Theorem read_gpr_num[local]:
  ∀k. k < 31 ⇒
      read_gpr (&k) =
        (λs. {(Value (s.regstate.bitvector_64_reg ("R" ++ num_to_dec_string k)), s)})
Proof
  CONV_TAC (bounded_forall_conv register_conv) >> simp[]
QED

Theorem read_gpr_eq:
  read_gpr n =
    if 0 ≤ n ∧ n < 31 then
      (λs. {(Value (s.regstate.bitvector_64_reg ("R" ++ num_to_dec_string (Num n))), s)})
    else read_regS R30_ref
Proof
  IF_CASES_TAC
  >- (`∃k. n = &k ∧ k < 31` by (qexists_tac `Num n` >> intLib.ARITH_TAC) >>
      gvs[read_gpr_num]) >>
  simp[armv9_p1Theory.read_gpr_def] >>
  rpt (IF_CASES_TAC >- gvs[]) >> rw[]
QED

Theorem write_gpr_num[local]:
  ∀k. k < 31 ⇒
      write_gpr (&k) v =
        (λs. {(Value (),
               s with regstate :=
                 s.regstate with bitvector_64_reg :=
                   (λreg. if reg = "R" ++ num_to_dec_string k then v
                          else s.regstate.bitvector_64_reg reg))})
Proof
  CONV_TAC (bounded_forall_conv register_conv) >> simp[]
QED

Theorem write_gpr_eq:
  write_gpr n v =
    if 0 ≤ n ∧ n < 31 then
      (λs. {(Value (),
             s with regstate :=
               s.regstate with bitvector_64_reg :=
                 (λreg. if reg = "R" ++ num_to_dec_string (Num n) then v
                        else s.regstate.bitvector_64_reg reg))})
    else write_regS R30_ref v
Proof
  IF_CASES_TAC
  >- (`∃k. n = &k ∧ k < 31` by (qexists_tac `Num n` >> intLib.ARITH_TAC) >>
      gvs[write_gpr_num]) >>
  simp[armv9_p1Theory.write_gpr_def] >>
  rpt (IF_CASES_TAC >- gvs[]) >> rw[]
QED

(* Register numbers are words' unsigned values; these state comparisons of
   them as comparisons of words, which bit-blasting decides. *)

Theorem w2n_lt_word_lo:
  k < dimword(:α) ⇒ (w2n (w:α word) < k ⇔ w <+ n2w k)
Proof
  simp[wordsTheory.WORD_LO]
QED

Theorem word_lo_w2n:
  k < dimword(:α) ⇒ (k < w2n (w:α word) ⇔ n2w k <+ w)
Proof
  simp[wordsTheory.WORD_LO]
QED

(* Bounds checks on list indices compare differences with 0. *)
Theorem int_sub_lt_0:
  &a − &b < 0 : int ⇔ a < b
Proof
  intLib.ARITH_TAC
QED

Theorem w2n_eq_n2w:
  k < dimword(:α) ⇒ (w2n (w:α word) = k ⇔ w = n2w k)
Proof
  Cases_on `w` >> simp[]
QED

Theorem w2n_le_word_ls:
  k < dimword(:α) ⇒ (w2n (w:α word) ≤ k ⇔ w <=+ n2w k)
Proof
  simp[wordsTheory.WORD_LS]
QED

(* A lookup in the specification's memory is a bounds check. *)
Theorem FLOOKUP_asl_mem:
  FLOOKUP (asl_mem m) k =
    if k < 18446744073709551616 then SOME (MAP bitU_of_bool (w2v (m (n2w k))))
    else NONE
Proof
  simp[asl_mem_def, finite_mapTheory.FLOOKUP_FUN_FMAP]
QED

(* Alignment, which the specification computes with integer division, as
   shifts of words. *)
Theorem n2w_align[local]:
  ∀k. n2w (2 ** k * (w2n (x:α word) DIV 2 ** k)) : α word = x >>> k << k
Proof
  gen_tac >>
  `x >>> k = n2w (w2n x DIV 2 ** k)`
    by (`w2n (x >>> k) = w2n x DIV 2 ** k` by simp[wordsTheory.w2n_lsr] >>
        pop_assum (SUBST1_TAC o SYM) >> simp[]) >>
  simp[wordsTheory.WORD_MUL_LSL, wordsTheory.word_mul_n2w]
QED

Theorem align_bits_word:
  align_bits instance_Sail2_values_Bitvector_Machine_word_mword_dict (x:α word) y =
    if y = 1 then x else if y = 2 then x >>> 1 << 1
    else if y = 4 then x >>> 2 << 2 else if y = 8 then x >>> 3 << 3
    else if y = 16 then x >>> 4 << 4
    else i2w (&w2n x / y * y)
Proof
  simp[sail2_valuesTheory.align_bits_def, sail2_valuesTheory.align_int_def,
       sail2_valuesTheory.instance_Sail2_values_Bitvector_Machine_word_mword_dict_def,
       lemTheory.w2ui_def] >>
  rw[] >> simp[integer_wordTheory.i2w_pos] >>
  simp (map (fn k => SIMP_RULE (srw_ss()) [] (Q.SPEC k n2w_align))
            [`1`, `2`, `3`, `4`])
QED

(* Register numbers below 31 name general-purpose registers. *)
Theorem w2n_lt_31:
  w2n (w:word5) < 31 ⇔ w ≠ 31w
Proof
  Cases_on `w` >> fs[]
QED

Theorem word5_eq_n2w:
  k < 32 ⇒ ((w:word5) = n2w k ⇔ w2n w = k)
Proof
  Cases_on `w` >> fs[]
QED

(* Memory reads check that each byte address, w2n a + k, is in range. *)
Theorem w2n_lt_64:
  w2n (w:word64) < 18446744073709551616
Proof
  mp_tac (INST_TYPE [alpha |-> ``:64``] wordsTheory.w2n_lt) >> simp[]
QED

Theorem w2n_add_lt_64:
  0 < k ∧ k < 18446744073709551616 ⇒
  (w2n (w:word64) + k < 18446744073709551616 ⇔
   w <+ n2w (18446744073709551616 - k))
Proof
  strip_tac >> simp[wordsTheory.WORD_LO]
QED

(* Memory reads address byte k of an access as n2w (w2n a + k). *)
Theorem n2w_w2n_add:
  n2w (w2n (w:α word) + k) = w + n2w k
Proof
  simp[GSYM wordsTheory.word_add_n2w]
QED

(* Addresses are sums computed through integers; as words, bit-blasting can
   decide the guards on them (alignment, say). *)
Theorem add_vec_word:
  add_vec (l:α word) r = l + r
Proof
  rw[sail2_operators_mwordsTheory.add_vec_def, sail2_valuesTheory.int_of_mword_def,
     lemTheory.w2ui_def, integerTheory.INT_ADD, integer_wordTheory.i2w_def,
     wordsTheory.word_add_def]
QED

Theorem add_vec_int_word:
  add_vec_int (l:α word) r = l + i2w r
Proof
  rw[sail2_operators_mwordsTheory.add_vec_int_def, sail2_operatorsTheory.arith_op_bv_int_def,
     sail2_valuesTheory.instance_Sail2_values_Bitvector_Machine_word_mword_dict_def,
     sail2_valuesTheory.int_of_mword_def, lemTheory.w2ui_def, integerTheory.INT_ADD,
     integer_wordTheory.i2w_def, wordsTheory.word_add_def]
QED

(* Loops of the specification (over the bytes of an unaligned access, say)
   by their recursion equation. *)
Theorem foreachM_rw =
  fst (Defn.tprove_no_defn
    ((sail2_monadic_combinatorsTheory.foreachM_def,
      sail2_monadic_combinatorsTheory.foreachM_ind),
     WF_REL_TAC `measure (LENGTH o FST)` >> rw[]))

(* The first iteration of the specification's whileM loops. Lem's whileM
   can't be unfolded further: the termination relation its definition
   assumes holds for no relation, so the recursive call stays as it is. *)
Theorem whileM_unfold =
  sail2_monadic_combinatorsTheory.whileM_curried_def
  |> Q.SPECL [`vars`, `cond`, `body`]
  |> PURE_ONCE_REWRITE_RULE [sail2_monadic_combinatorsTheory.whileM_tupled_primitive_def]
  |> PURE_ONCE_REWRITE_RULE [relationTheory.WFREC_DEF]
  |> BETA_RULE
  |> SIMP_RULE bool_ss [pairTheory.pair_case_thm, combinTheory.I_THM]
  |> Q.GENL [`vars`, `cond`, `body`]

(* A whileM loop whose condition is false at once. *)
Theorem whileM_stopped:
  ∀vars cond body. cond vars = returnS F ⇒ whileM vars cond body = returnS vars
Proof
  rpt strip_tac >> ONCE_REWRITE_TAC [whileM_unfold] >>
  simp[sail2_concurrency_interfaceTheory.bind_def,
       sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def,
       FUN_EQ_THM]
QED

(* Powers of two the specification checks: the maximum SVE vector length
   (IsPow2), and element sizes rounded up (CeilPow2). *)
val pow2_tac =
  rewrite_tac[FUN_EQ_THM] >> gen_tac >>
  rewrite_tac[armv9_p2Theory.IsPow2_def, armv9_p2Theory.CeilPow2_def,
              armv9_p2Theory.FloorPow2_def, sail2_valuesTheory.while_def] >>
  CONV_TAC EVAL >> rewrite_tac[]

Theorem IsPow2_2048:
  IsPow2 2048 = returnS T
Proof
  pow2_tac
QED

Theorem CeilPow2_eqs:
  CeilPow2 8 = returnS 8 ∧ CeilPow2 16 = returnS 16 ∧ CeilPow2 32 = returnS 32 ∧
  CeilPow2 64 = returnS 64 ∧ CeilPow2 128 = returnS 128
Proof
  rpt conj_tac >> pow2_tac
QED

(* Bits of memory are bitU_of_bool of the bits of bytes; reading them back
   gives the bits. *)
Theorem bool_of_bitU_eq:
  bool_of_bitU B0 = SOME F ∧ bool_of_bitU B1 = SOME T ∧ bool_of_bitU BU = NONE ∧
  bool_of_bitU (if b then B1 else B0) = SOME b
Proof
  simp[sail2_valuesTheory.bool_of_bitU_def] >> Cases_on `b` >> simp[]
QED

(* The feature register as a list of literals, for evaluation. *)
Theorem asl_features_eq = EVAL ``asl_features``
Theorem asl_features_v94_eq = EVAL ``features_of asl_profile_v94``

(* The instruction the specification fetches, as bits of memory. *)
Theorem fetch_bits:
    v2w [s.mem (s.pc + 3w) ' 7; s.mem (s.pc + 3w) ' 6; s.mem (s.pc + 3w) ' 5;
         s.mem (s.pc + 3w) ' 4; s.mem (s.pc + 3w) ' 3; s.mem (s.pc + 3w) ' 2;
         s.mem (s.pc + 3w) ' 1; s.mem (s.pc + 3w) ' 0; s.mem (s.pc + 2w) ' 7;
         s.mem (s.pc + 2w) ' 6; s.mem (s.pc + 2w) ' 5; s.mem (s.pc + 2w) ' 4;
         s.mem (s.pc + 2w) ' 3; s.mem (s.pc + 2w) ' 2; s.mem (s.pc + 2w) ' 1;
         s.mem (s.pc + 2w) ' 0; s.mem (s.pc + 1w) ' 7; s.mem (s.pc + 1w) ' 6;
         s.mem (s.pc + 1w) ' 5; s.mem (s.pc + 1w) ' 4; s.mem (s.pc + 1w) ' 3;
         s.mem (s.pc + 1w) ' 2; s.mem (s.pc + 1w) ' 1; s.mem (s.pc + 1w) ' 0;
         s.mem s.pc ' 7; s.mem s.pc ' 6; s.mem s.pc ' 5; s.mem s.pc ' 4;
         s.mem s.pc ' 3; s.mem s.pc ' 2; s.mem s.pc ' 1; s.mem s.pc ' 0] : word32 =
    fetch functional_storage s
Proof
  simp[arm64IsaTheory.fetch_def, numLib.SUC_RULE arm64IsaTheory.read_bytes_def,
       arm64IsaTheory.functional_storage_def] >>
  blastLib.BBLAST_TAC
QED

(* A doubleword the specification loads from memory, as arm64-hol reads it. *)
Theorem load_bits:
    v2w [s.mem (a + 7w) ' 7; s.mem (a + 7w) ' 6; s.mem (a + 7w) ' 5;
         s.mem (a + 7w) ' 4; s.mem (a + 7w) ' 3; s.mem (a + 7w) ' 2;
         s.mem (a + 7w) ' 1; s.mem (a + 7w) ' 0; s.mem (a + 6w) ' 7;
         s.mem (a + 6w) ' 6; s.mem (a + 6w) ' 5; s.mem (a + 6w) ' 4;
         s.mem (a + 6w) ' 3; s.mem (a + 6w) ' 2; s.mem (a + 6w) ' 1;
         s.mem (a + 6w) ' 0; s.mem (a + 5w) ' 7; s.mem (a + 5w) ' 6;
         s.mem (a + 5w) ' 5; s.mem (a + 5w) ' 4; s.mem (a + 5w) ' 3;
         s.mem (a + 5w) ' 2; s.mem (a + 5w) ' 1; s.mem (a + 5w) ' 0;
         s.mem (a + 4w) ' 7; s.mem (a + 4w) ' 6; s.mem (a + 4w) ' 5;
         s.mem (a + 4w) ' 4; s.mem (a + 4w) ' 3; s.mem (a + 4w) ' 2;
         s.mem (a + 4w) ' 1; s.mem (a + 4w) ' 0; s.mem (a + 3w) ' 7;
         s.mem (a + 3w) ' 6; s.mem (a + 3w) ' 5; s.mem (a + 3w) ' 4;
         s.mem (a + 3w) ' 3; s.mem (a + 3w) ' 2; s.mem (a + 3w) ' 1;
         s.mem (a + 3w) ' 0; s.mem (a + 2w) ' 7; s.mem (a + 2w) ' 6;
         s.mem (a + 2w) ' 5; s.mem (a + 2w) ' 4; s.mem (a + 2w) ' 3;
         s.mem (a + 2w) ' 2; s.mem (a + 2w) ' 1; s.mem (a + 2w) ' 0;
         s.mem (a + 1w) ' 7; s.mem (a + 1w) ' 6; s.mem (a + 1w) ' 5;
         s.mem (a + 1w) ' 4; s.mem (a + 1w) ' 3; s.mem (a + 1w) ' 2;
         s.mem (a + 1w) ' 1; s.mem (a + 1w) ' 0; s.mem a ' 7; s.mem a ' 6; s.mem a ' 5;
         s.mem a ' 4; s.mem a ' 3; s.mem a ' 2; s.mem a ' 1; s.mem a ' 0] : word64 =
    w2w (read_bytes functional_storage 8 s a)
Proof
  simp[numLib.SUC_RULE arm64IsaTheory.read_bytes_def,
       arm64IsaTheory.functional_storage_def] >>
  blastLib.BBLAST_TAC
QED

(* A store changes only memory. *)
Theorem write_bytes_fields:
  ∀n a v s.
    (write_bytes ops n a v s).regs = s.regs ∧ (write_bytes ops n a v s).sp = s.sp ∧
    (write_bytes ops n a v s).pc = s.pc ∧ (write_bytes ops n a v s).nzcv = s.nzcv ∧
    (write_bytes ops n a v s).vregs = s.vregs ∧
    (write_bytes ops n a v s).perms = s.perms
Proof
  Induct >> simp[arm64IsaTheory.write_bytes_def]
QED

Theorem write_bytes_fp_fields:
  ∀n a v s.
    (write_bytes ops n a v s).fpcr = s.fpcr ∧
    (write_bytes ops n a v s).fpsr = s.fpsr
Proof
  Induct >> simp[arm64IsaTheory.write_bytes_def]
QED

(* The bytes of an aligned doubleword do not wrap around the address space. *)
Theorem aligned8_w2n:
  (2 >< 0) (a:word64) = (0w:word3) ⇒
  w2n a + 1 = w2n (a + 1w) ∧ w2n a + 2 = w2n (a + 2w) ∧
  w2n a + 3 = w2n (a + 3w) ∧ w2n a + 4 = w2n (a + 4w) ∧
  w2n a + 5 = w2n (a + 5w) ∧ w2n a + 6 = w2n (a + 6w) ∧
  w2n a + 7 = w2n (a + 7w)
Proof
  strip_tac >>
  `a <=+ 0xFFFFFFFFFFFFFFF8w` by (pop_assum mp_tac >> blastLib.BBLAST_TAC) >>
  fs[wordsTheory.WORD_LS, wordsTheory.word_add_def]
QED

Theorem bits_round[local]:
  EVERY (λb. b = B0 ∨ b = B1) l ⇒ MAP bitU_of_bool (MAP (λb. b = B1) l) = l
Proof
  Induct_on `l` >> rw[sail2_valuesTheory.bitU_of_bool_def] >> rw[]
QED

(* A stored bit, as the specification lists it. *)
Theorem bitU_cond_eq:
  ((if c then B1 else B0) = B1 ⇔ c) ∧ ((if c then B1 else B0) = B0 ⇔ ¬c)
Proof
  rw[]
QED

(* A byte the specification stores, as arm64-hol stores it. *)
Theorem asl_mem_update:
  LENGTH l = 8 ∧ EVERY (λb. b = B0 ∨ b = B1) l ⇒
  asl_mem m |+ (w2n a, l) = asl_mem ((a =+ v2w (MAP (λb. b = B1) l)) m)
Proof
  rw[finite_mapTheory.fmap_eq_flookup, finite_mapTheory.FLOOKUP_UPDATE,
     FLOOKUP_asl_mem, combinTheory.APPLY_UPDATE_THM] >>
  `w2n a < 18446744073709551616` by simp[wordsTheory.w2n_lt |> INST_TYPE [alpha |-> ``:64``] |> SIMP_RULE (srw_ss()) []] >>
  Cases_on `x < 18446744073709551616` >> simp[] >>
  Cases_on `a = n2w x` >>
  gvs[bitstringTheory.w2v_v2w, bitstringTheory.fixwidth_id_imp, bits_round, w2n_eq_n2w]
QED

(* The specification's register named for a general-purpose register
   number, as arm64-hol's register. *)
Theorem fpcr_zero_of_full:
  state_rel s asl ∧ arm64_asl_full asl ⇒ s.fpcr && 0x07FFBF07w = 0w
Proof
  rw[state_rel_def, arm64_asl_full_def] >> gvs[]
QED

Theorem state_rel_gpr:
  state_rel s asl ⇒ n ≠ 31w ⇒
  asl.regstate.bitvector_64_reg (STRING #"R" (toString (w2n n))) = s.regs n
Proof
  rw[state_rel_def, gpr_rel_def] >>
  first_x_assum (qspec_then `w2n n` mp_tac) >> simp[w2n_lt_31]
QED

(* The specification computes 32-bit results on the low halves of 64-bit
   values, as arm64-hol's w2w does. *)
Theorem low_word32:
  (31 >< 0) (w:word64) : word32 = w2w w ∧
  w2w (¬w : word64) : word32 = ¬w2w w ∧
  w2w (w2w (x:word12) : word64) : word32 = w2w x ∧
  w2w ((w2w (x:word12) : word64) << k) : word32 = w2w x << k
Proof
  rpt conj_tac >- blastLib.BBLAST_TAC >- blastLib.BBLAST_TAC >- blastLib.BBLAST_TAC >>
  srw_tac [wordsLib.WORD_BIT_EQ_ss] [] >> eq_tac >> rw[]
QED

(* The flags the specification writes to PSTATE, as arm64-hol's. *)
Theorem flags_word_bits:
  (3 >< 3) (flags_word f) = v2w [FST f] : 1 word ∧
  (2 >< 2) (flags_word f) = v2w [FST (SND f)] : 1 word ∧
  (1 >< 1) (flags_word f) = v2w [FST (SND (SND f))] : 1 word ∧
  (0 >< 0) (flags_word f) = v2w [SND (SND (SND f))] : 1 word
Proof
  PairCases_on `f` >> Cases_on `f0` >> Cases_on `f1` >> Cases_on `f2` >> Cases_on `f3` >>
  EVAL_TAC
QED

Theorem extract_63_0_2048[local]:
  (63 >< 0) (x : 2048 word) : word64 = w2w (w2w x : word128)
Proof
  srw_tac [wordsLib.WORD_BIT_EQ_ss] []
QED

(* The low 64 bits of the specification's Z register for a SIMD&FP register
   number, as evaluation leaves them, as arm64-hol's. *)
Theorem state_rel_vreg64:
  state_rel s asl ⇒
  (63 >< 0) (EL (Num (ABS (31 − &w2n n)))
               (asl.regstate.vector_32_bitvector_2048_reg "_Z")) : word64 =
  w2w (s.vregs n)
Proof
  rw[state_rel_def, vreg_rel_def, armv9_typesTheory.Z_ref_def] >>
  `w2n n < 32` by (Cases_on `n` >> fs[]) >>
  first_x_assum (qspec_then `w2n n` mp_tac) >>
  simp[sail2_valuesTheory.access_list_dec_def, sail2_valuesTheory.access_list_inc_def,
       sail2_valuesTheory.nat_of_int_def, integerTheory.INT_SUB, extract_63_0_2048]
QED

(* A write of a SIMD&FP register, as evaluation leaves it: the specification
   numbers the Z registers from the end of its list. *)
Theorem Num_ABS_31_w2n:
  Num (ABS (31 − &w2n (d:word5))) = 31 − w2n d
Proof
  `w2n d < 32` by (Cases_on `d` >> fs[]) >>
  `31 − &w2n d = &(31 − w2n d) : int` by (simp[] >> intLib.ARITH_TAC) >>
  simp[integerTheory.INT_ABS_NUM, integerTheory.NUM_OF_INT]
QED

Theorem access_list_dec_LUPDATE:
  LENGTH zs = 32 ∧ m < 32 ∧ k < 32 ⇒
  access_list_dec (LUPDATE x (31 − k) zs) (&m) =
  if k = m then x else access_list_dec zs (&m)
Proof
  strip_tac >>
  `nat_of_int (31 − &m) = 31 − m`
    by (`31 − &m = &(31 − m) : int` by intLib.ARITH_TAC >>
        simp[sail2_valuesTheory.nat_of_int_def, integerTheory.INT_ABS_NUM,
             integerTheory.NUM_OF_INT, integerTheory.INT_NOT_LT, integerTheory.INT_POS]) >>
  simp[sail2_valuesTheory.access_list_dec_def, sail2_valuesTheory.access_list_inc_def,
       LENGTH_LUPDATE, EL_LUPDATE] >>
  Cases_on `k = m` >> simp[]
QED

Theorem BIT_ones64[local]:
  j < 64 ⇒ BIT j 18446744073709551615
Proof
  strip_tac >> `18446744073709551615 = (2:num) EXP 64 - 1` by simp[] >>
  pop_assum SUBST1_TAC >> rewrite_tac[BIT_EXP_SUB1] >> simp[]
QED

(* FMOV Dd, Xn when the upper bits are zeroed up to the current vector
   length (128): the low 128 bits are the value. *)
Theorem w2w_write_low64:
  (w2w (word_modify (λi. COND (i ≤ 63) ((v:word64) ' i))
          (¬(i2w 18446744073709551615 ≪ 64) && (z:2048 word))) : word128) = w2w v
Proof
  `i2w 18446744073709551615 : 2048 word = n2w 18446744073709551615`
     by simp[i2w_def] >>
  pop_assum SUBST1_TAC >>
  srw_tac[fcpLib.FCP_ss, wordsLib.SIZES_ss]
    [wordsTheory.w2w, wordsTheory.word_modify_def, wordsTheory.word_and_def,
     wordsTheory.word_1comp_def, wordsTheory.word_lsl_def] >>
  `i < 2048` by fs[] >>
  Cases_on `i ≤ 63` >>
  asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss ++ wordsLib.SIZES_ss ++ ARITH_ss)
    [wordsTheory.word_index, BIT_ones64]
QED

Theorem word1_condition_eq[local]:
  (((x:word1) = 1w) ⇔ y = 1w) ⇔ x = y
Proof
  blastLib.BBLAST_TAC
QED

Theorem word1_condition_zero[local]:
  (x:word1) = 0w ⇔ x ≠ 1w
Proof
  blastLib.BBLAST_TAC
QED

(* Conditions inspect only NZCV, including the two always-true encodings. *)
Theorem ConditionHolds_word:
  ConditionHolds cond =
    bindS (read_regS PSTATE_ref)
      (λp. returnS
        (condition_holds cond
          (p.ProcState_N = 1w, p.ProcState_Z = 1w,
           p.ProcState_C = 1w, p.ProcState_V = 1w)))
Proof
  wordsLib.Cases_on_word_value `cond` >>
  CONV_TAC register_conv >>
  simp[word1_condition_eq] >>
  rpt gen_tac >> IF_CASES_TAC >>
  fs[sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def,
     word1_condition_eq, word1_condition_zero]
QED

Theorem add_one_snoc[local]:
  add_one_bool_ignore_overflow [] = [] ∧
  add_one_bool_ignore_overflow (SNOC b bs) =
    if b then SNOC F (add_one_bool_ignore_overflow bs) else SNOC T bs
Proof
  Cases_on `b` >> simp[sail2_valuesTheory.add_one_bool_ignore_overflow_def] >>
  ntac 2 (simp[Once sail2_valuesTheory.add_one_bool_ignore_overflow_aux_def,
       listTheory.REVERSE_SNOC])
QED

Theorem v2n_add_one[local]:
  ∀bs. v2n (add_one_bool_ignore_overflow bs) =
       if EVERY I bs then 0 else v2n bs + 1
Proof
  Induct using SNOC_INDUCT >> simp[add_one_snoc, v2n] >>
  gen_tac >> Cases_on `x` >> Cases_on `EVERY I bs` >>
  gvs[add_one_snoc, SNOC_APPEND, v2n_APPEND, v2n, listTheory.EVERY_MEM, listTheory.EXISTS_MEM] >>
  asm_rewrite_tac[] >>
  `¬∀e. MEM e bs ⇒ e` by metis_tac[] >>
  asm_rewrite_tac[] >> decide_tac
QED

Theorem v2n_negated[local]:
  ∀bs. v2n (MAP $¬ bs) + v2n bs + 1 = 2 ** LENGTH bs
Proof
  Induct >> simp[v2n, EXP] >> Cases_on `h` >> simp[v2n] >> decide_tac
QED

Theorem v2n_all_ones[local]:
  ∀bs. EVERY I bs ⇔ v2n (MAP $¬ bs) = 0
Proof
  Induct >> simp[v2n] >> Cases_on `h` >> gvs[v2n, EXP_POS]
QED

Theorem add_one_length[local]:
  ∀bs. LENGTH (add_one_bool_ignore_overflow bs) = LENGTH bs
Proof
  Induct using SNOC_INDUCT >> simp[add_one_snoc] >>
  gen_tac >> Cases_on `x` >> simp[LENGTH_SNOC]
QED

Theorem v2w_v2n[local]:
  v2w bs = n2w (v2n bs) : α word
Proof
  simp[v2w_n2w_thm]
QED

Theorem v2w_add_one_negate[local]:
  LENGTH bs = dimindex(:α) ⇒
  (v2w (add_one_bool_ignore_overflow (MAP $¬ bs)) : α word) = -v2w bs
Proof
  strip_tac >>
  `v2n bs < dimword(:α)` by metis_tac[v2n_lt, wordsTheory.dimword_def] >>
  `v2n (MAP $¬ bs) + 1 = dimword(:α) - v2n bs`
    by (mp_tac (Q.SPEC `bs` v2n_negated) >>
        asm_rewrite_tac[wordsTheory.dimword_def] >> decide_tac) >>
  Cases_on `EVERY I (MAP $¬ bs)` >>
  asm_simp_tac bool_ss
    [v2w_v2n, v2n_add_one, wordsTheory.word_2comp_n2w, LESS_MOD] >>
  `MAP $¬ (MAP $¬ bs) = bs` by (POP_ASSUM_LIST (K ALL_TAC) >> Induct_on `bs` >> simp[]) >>
  fs[v2n_all_ones] >> simp[wordsTheory.n2w_dimword]
QED

Theorem integer_subrange_word:
  integer_subrange (z : int) (&dimindex(:α) - 1) 0 : α word = i2w z
Proof
  Cases_on `z` using integerTheory.INT_NUM_CASES >>
  simp[integer_subrange_nat, i2w_pos] >>
  rename1 `integer_subrange (-&n) _ _ = _` >>
  Cases_on `n = 0` >> gvs[integer_subrange_nat, i2w_pos] >>
  `0 + &dimindex(:α) - 1 = &dimindex(:α) - 1 : int ∧
    &dimindex(:α) - 1 - 0 + 1 = &dimindex(:α) : int ∧
    &dimindex(:α) - 1 - (&dimindex(:α) - 1) = 0 : int` by intLib.ARITH_TAC >>
  simp[armv9_p1Theory.integer_subrange_def, sail2_operators_mwordsTheory.get_slice_int_def,
       sail2_operatorsTheory.get_slice_int_bv_def,
       sail2_valuesTheory.instance_Sail2_values_Bitvector_Machine_word_mword_dict_def,
       sail2_valuesTheory.bools_of_int_def, sail2_valuesTheory.subrange_list_def,
       sail2_valuesTheory.subrange_list_dec_def, sail2_valuesTheory.subrange_list_inc_def,
       bools_of_nat_w2v, length_w2v, v2w_w2v, add_one_length, integerTheory.int_ge,
       sail2_valuesTheory.nat_of_int_def] >>
  simp[ETA_THM, TAKE_LENGTH_TOO_LONG, add_one_length, length_w2v,
       v2w_add_one_negate, i2w_def] >>
  ACCEPT_TAC (GSYM (ISPEC ``n2w n : α word`` wordsTheory.WORD_NEG_MUL))
QED

Theorem integer_subrange_as_word:
  integer_subrange z hi lo : α word =
  if lo = 0 ∧ hi = &dimindex(:α) - 1 then i2w z
  else get_slice_int (hi - lo + 1) z lo
Proof
  Cases_on `lo = 0 ∧ hi = &dimindex(:α) - 1` >- gvs[integer_subrange_word] >>
  simp[armv9_p1Theory.integer_subrange_def]
QED

Theorem bools_of_int_w2v[local]:
  bools_of_int (&dimindex(:α)) z = w2v (i2w z : α word)
Proof
  Cases_on `z` using integerTheory.INT_NUM_CASES >>
  simp[sail2_valuesTheory.bools_of_int_def, bools_of_nat_w2v, i2w_pos, integerTheory.int_ge] >>
  rename1 `_ = w2v (i2w (-&n) : α word)` >>
  Cases_on `n = 0` >>
  gvs[sail2_valuesTheory.bools_of_int_def, bools_of_nat_w2v, i2w_pos, integerTheory.int_ge] >>
  qmatch_goalsub_abbrev_tac `add_one_bool_ignore_overflow bs` >>
  `LENGTH (add_one_bool_ignore_overflow bs) = dimindex(:α)` by
    simp[Abbr `bs`, add_one_length, length_w2v] >>
  `v2w (add_one_bool_ignore_overflow bs) : α word = i2w (-&n)` by
    (simp[Abbr `bs`, ETA_THM, length_w2v, v2w_add_one_negate, v2w_w2v, i2w_def] >>
     ACCEPT_TAC (GSYM (ISPEC ``n2w n : α word`` wordsTheory.WORD_NEG_MUL))) >>
  qpat_x_assum `v2w (add_one_bool_ignore_overflow bs) = i2w _`
    (mp_tac o AP_TERM ``w2v : α word -> bool list``) >>
  simp[w2v_v2w, fixwidth_id]
QED

Theorem integer_subrange_high64:
  integer_subrange z 127 64 : word64 = (127 >< 64) (i2w z : word128)
Proof
  simp[armv9_p1Theory.integer_subrange_def, sail2_operators_mwordsTheory.get_slice_int_def,
       sail2_operatorsTheory.get_slice_int_bv_def,
       sail2_valuesTheory.instance_Sail2_values_Bitvector_Machine_word_mword_dict_def,
       sail2_valuesTheory.subrange_list_def, sail2_valuesTheory.subrange_list_dec_def,
       sail2_valuesTheory.subrange_list_inc_def, sail2_valuesTheory.nat_of_int_def,
       SIMP_RULE (srw_ss()) [] (INST_TYPE [alpha |-> ``:128``] bools_of_int_w2v),
       length_w2v, v2w_w2v] >>
  mp_tac (Q.SPECL [`127`, `64`, `w2v (i2w z : word128)`]
    (INST_TYPE [alpha |-> ``:128``, beta |-> ``:64``] extract_v2w)) >>
  simp[field_def, shiftr_def, length_w2v, v2w_w2v, fixwidth_id_imp, listTheory.LENGTH_TAKE]
QED

Theorem execute_mul_high_word =
  PURE_REWRITE_RULE [LET_THM, integer_subrange_high64]
    armv9_p30Theory.execute_aarch64_instrs_integer_arithmetic_mul_widening_64_128hi_def

Theorem round_towards_zero_neg[local]:
  RoundTowardsZero (-r) = -RoundTowardsZero r
Proof
  Cases_on `r = 0` >- simp[armv9_p1Theory.RoundTowardsZero_def] >>
  `(-r < 0) ⇔ ¬(r < 0)` by
    (simp[realTheory.REAL_NEG_LT0, realTheory.REAL_NOT_LT] >>
     metis_tac[realTheory.REAL_LE_LT, realTheory.REAL_LT_IMP_LE]) >>
  Cases_on `r < 0` >>
  ASM_REWRITE_TAC[armv9_p1Theory.RoundTowardsZero_def,
    intrealTheory.real_of_int_num, intrealTheory.INT_FLOOR_NEG, intrealTheory.INT_CEILING_NEG] >>
  simp[]
QED

Theorem round_towards_zero_positive[local]:
  0 < d ⇒ RoundTowardsZero ((&n : real) / &d) = &(n DIV d)
Proof
  strip_tac >>
  `0 ≤ ((&n : real) / &d)` by simp[realTheory.REAL_LE_DIV, realTheory.REAL_LT] >>
  simp[armv9_p1Theory.RoundTowardsZero_def, GSYM realTheory.REAL_NOT_LE,
       intrealTheory.INT_FLOOR_EQNS, integerTheory.INT_DIV]
QED

Theorem round_towards_zero_quot[local]:
  d ≠ 0 ⇒ RoundTowardsZero (real_of_int n / real_of_int d) = n quot d
Proof
  Cases_on `n` using integerTheory.INT_NUM_CASES >>
  Cases_on `d` using integerTheory.INT_NUM_CASES >>
  simp[realTheory.REAL_DIV_LNEG, realTheory.REAL_DIV_RNEG, intrealTheory.real_of_int_num,
       integerTheory.INT_QUOT_NEG, integerTheory.INT_QUOT,
       round_towards_zero_positive, round_towards_zero_neg,
       arithmeticTheory.NOT_ZERO_LT_ZERO] >>
  simp[armv9_p1Theory.RoundTowardsZero_def, intrealTheory.INT_FLOOR_EQNS]
QED

Theorem round_towards_zero_divide[local]:
  RoundTowardsZero (real_of_int n / real_of_int d) = if d = 0 then 0 else n quot d
Proof
  Cases_on `d = 0` >-
    simp[realTheory.real_div, armv9_p1Theory.RoundTowardsZero_def, intrealTheory.INT_FLOOR_EQNS] >>
  simp[round_towards_zero_quot]
QED

Theorem execute_divide_quot =
  PURE_REWRITE_RULE [LET_THM, round_towards_zero_divide]
    armv9_p30Theory.execute_aarch64_instrs_integer_arithmetic_div_def

Theorem shift_reg32:
  (w2w (shift_reg F 0w k x) : word32) = (w2w x : word32) << k ∧
  (w2w (shift_reg F 1w k x) : word32) = (w2w x : word32) >>> k ∧
  (w2w (shift_reg F 2w k x) : word32) = (w2w x : word32) >> k ∧
  (w2w (shift_reg F 3w k x) : word32) =
     (w2w x : word32) >>> k || (w2w x : word32) << (32 - k)
Proof
  simp[shift_reg_def, lane_def, signed_lane_def, lane_size_def] >>
  simp[GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >>
  rpt strip_tac >>
  asm_simp_tac (std_ss ++ wordsLib.SIZES_ss ++ fcpLib.FCP_ss ++ numSimps.ARITH_ss)
    [wordsTheory.w2w, wordsTheory.sw2sw, wordsTheory.word_msb_def, wordsTheory.word_or_def,
     wordsTheory.word_lsl_def, wordsTheory.word_lsr_def, wordsTheory.word_asr_def] >>
  Cases_on `k + x' < 64` >>
  asm_simp_tac (std_ss ++ wordsLib.SIZES_ss ++ numSimps.ARITH_ss)
    [wordsTheory.w2w] >>
  Cases_on `k + x' < 32` >> fs[GSYM arithmeticTheory.NOT_LESS] >> decide_tac
QED

Theorem shift_reg32_result:
  shift_reg F 0w k x = w2w ((w2w x : word32) << k) ∧
  shift_reg F 1w k x = w2w ((w2w x : word32) >>> k) ∧
  shift_reg F 2w k x = w2w ((w2w x : word32) >> k) ∧
  shift_reg F 3w k x = w2w ((w2w x : word32) >>> k || (w2w x : word32) << (32 - k))
Proof
  `∀w : word32. (w2w (w2w w : word64) : word32) = w` by (gen_tac >> blastLib.BBLAST_TAC) >>
  `∀sh. w2w (w2w (shift_reg F sh k x) : word32) = shift_reg F sh k x`
    by simp[shift_reg_def, lane_def] >>
  metis_tac[shift_reg32]
QED

Theorem amount_top_bit:
  (amount : word6) ' 5 ⇔ word_bit 5 amount
Proof
  simp[wordsTheory.word_bit_def]
QED

Theorem word6_index_bounds:
  w2n (k : word6) < 64 ∧ (¬word_bit 5 k ⇒ w2n k < 32)
Proof
  conj_tac >- (mp_tac (INST_TYPE [alpha |-> ``:6``] wordsTheory.w2n_lt) >> simp[]) >>
  simp[w2n_lt_word_lo] >> blastLib.BBLAST_TAC
QED

Theorem ror_nonnegative:
  ROR (x : α word) (&n) = x #>> n
Proof
  `0 < dimindex(:α)` by simp[] >>
  `n MOD dimindex(:α) < dimindex(:α)` by simp[] >>
  `(&dimindex(:α) − &(n MOD dimindex(:α)) : int) = &(dimindex(:α) − n MOD dimindex(:α))`
    by (irule integerTheory.INT_SUB >> simp[arithmeticTheory.LESS_IMP_LESS_OR_EQ]) >>
  Cases_on `n = 0` >- simp[armv9_p1Theory.ROR_def, wordsTheory.SHIFT_ZERO] >>
  simp[armv9_p1Theory.ROR_def, wordsTheory.word_len_def, integerTheory.INT_MOD] >>
  simp[
       sail2_operators_mwordsTheory.or_vec_def,
       sail2_operators_mwordsTheory.shiftr_def, sail2_operators_mwordsTheory.shiftl_def,
       sail2_operatorsTheory.shiftr_mword_def, sail2_operatorsTheory.shiftl_mword_def,
       sail2_valuesTheory.nat_of_int_def, integerTheory.int_ge] >>
  simp[Once word_ror_alt, Once wordsTheory.WORD_OR_COMM]
QED

Theorem zero_flag_word[local]:
  IsZeroBit (w : α word) = (v2w [w = 0w] : word1)
Proof
  simp[armv9_p1Theory.IsZeroBit_def, armv9_p1Theory.IsZero_def,
       sail2_operators_mwordsTheory.zeros_def] >>
  Cases_on `w = 0w` >> simp[v2w_F, v2w_T]
QED

Theorem logical_flag_slices[local]:
  (subrange_vec_dec (concat_vec (concat_vec (v2w [n] : word1) (v2w [z] : word1) : word2)
      (0w : word2) : word4) 3 3 : word1) = v2w [n] ∧
  (subrange_vec_dec (concat_vec (concat_vec (v2w [n] : word1) (v2w [z] : word1) : word2)
      (0w : word2) : word4) 2 2 : word1) = v2w [z] ∧
  (subrange_vec_dec (concat_vec (concat_vec (v2w [n] : word1) (v2w [z] : word1) : word2)
      (0w : word2) : word4) 1 1 : word1) = 0w ∧
  (subrange_vec_dec (concat_vec (concat_vec (v2w [n] : word1) (v2w [z] : word1) : word2)
      (0w : word2) : word4) 0 0 : word1) = 0w
Proof
  Cases_on `n` >> Cases_on `z` >> REWRITE_TAC[LET_THM, v2w_T, v2w_F] >> EVAL_TAC
QED

Theorem size_itself_dimindex[local]:
  size_itself_int (sz : α itself) = &dimindex(:α)
Proof
  simp[sail2_valuesTheory.size_itself_int_def, lem_machine_wordTheory.size_itself_def]
QED

Theorem execute_logical_shifted_word =
  SIMP_RULE bool_ss [LET_THM, size_itself_dimindex, zero_flag_word,
    vec_of_bits_msb, SIMP_RULE bool_ss [LET_THM] logical_flag_slices]
    armv9_p25Theory.execute_aarch64_instrs_integer_logical_shiftedreg_def

Theorem int_of_nat_of_int[local]:
  (&(nat_of_int p) : int) = if p < 0 then 0 else p
Proof
  Cases_on `p < 0` >> simp[sail2_valuesTheory.nat_of_int_def] >>
  `0 ≤ p` by intLib.ARITH_TAC >>
  `ABS p = p` by simp[integerTheory.INT_ABS_EQ_ID] >>
  simp[integerTheory.INT_OF_NUM]
QED

Theorem move_wide_insert_word[local]:
  sail2_operators_mwords$update_subrange_vec_dec
    (x : α word) ((position : int) + 15) position (imm : word16) =
  (w2w imm << nat_of_int position) &&
    ((nat_of_int (position + 15) '' nat_of_int position) (-1w : α word)) ||
  x && ¬((nat_of_int (position + 15) '' nat_of_int position) (-1w : α word))
Proof
  simp_tac bool_ss [sail2_operators_mwordsTheory.update_subrange_vec_dec_def, LET_THM] >>
  irule (SIMP_RULE bool_ss [LET_THM] wordsTheory.bit_field_insert) >>
  `(&(nat_of_int (position + 15)) : int) < &(nat_of_int position) + 16` by
    (simp[int_of_nat_of_int] >> rpt IF_CASES_TAC >> intLib.ARITH_TAC) >>
  fs[integerTheory.INT_ADD]
QED

(* Keep the immediate as a word while inserting it into the result. *)
Theorem execute_move_wide_word =
  SIMP_RULE bool_ss [LET_THM, move_wide_insert_word]
    armv9_p30Theory.execute_aarch64_instrs_integer_ins_ext_insert_movewide_def

Theorem foreachE_rw[local] =
  fst (Defn.tprove_no_defn
    ((sail2_monadic_combinatorsTheory.foreachE_def,
      sail2_monadic_combinatorsTheory.foreachE_ind),
     WF_REL_TAC `measure (LENGTH o FST)` >> rw[]))

Theorem vec_of_bits_at:
  k < dimindex(:α) ⇒
  ((vec_of_bits [access_vec_dec (w : α word) (&k)] : word1) = 1w ⇔ word_bit k w)
Proof
  strip_tac >>
  `&dimindex(:α) - 1 - &k = &(dimindex(:α) - 1 - k) : int` by intLib.ARITH_TAC >>
  `dimindex(:α) - 1 - (dimindex(:α) - 1 - k) = k` by decide_tac >>
  `dimindex(:α) - 1 - k < dimindex(:α)` by decide_tac >>
  simp[access_vec_dec_word, sail2_valuesTheory.nat_of_int_def, wordsTheory.word_bit_def] >>
  Cases_on `w ' k` >> simp[sail2_valuesTheory.bitU_of_bool_def] >> EVAL_TAC >> simp[]
QED

Theorem descending_indices[local]:
  index_list (&0 - 1) 0 (-1) = [] ∧
  index_list (&(SUC n) - 1) 0 (-1) = &n :: index_list (&n - 1) 0 (-1)
Proof
  `&(SUC n) - 1 = &n : int` by
    (REWRITE_TAC[arithmeticTheory.ADD1, GSYM integerTheory.INT_ADD] >> intLib.ARITH_TAC) >>
  ASM_REWRITE_TAC[] >> CONJ_TAC >>
  CONV_TAC (LHS_CONV (REWR_CONV (SPEC_ALL sail2_valuesAuxiliaryTheory.index_list_rw))) >>
  simp[integerTheory.int_sub]
QED

Theorem highest_set_bit_loop[local]:
  n ≤ dimindex(:α) ∧ n ≤ dimindex(:64) ⇒
  pure_early_return
    (either_bind
       (foreachE (index_list (&n - 1) 0 (-1)) ()
          (λi u. if (vec_of_bits [access_vec_dec (w : α word) i] : word1) = 1w
                  then INL i else INR ()))
       (λu. INR (-1))) = &n - &(leading_zeros n (w2w w)) - 1
Proof
  Induct_on `n` >- simp[descending_indices, Once foreachE_rw,
    sail2_concurrency_interfaceTheory.either_bind_def,
    sail2_concurrency_interfaceTheory.pure_early_return_def, leading_zeros_def] >>
  rpt strip_tac >>
  ASM_SIMP_TAC bool_ss [descending_indices, Once foreachE_rw,
    sail2_concurrency_interfaceTheory.either_bind_def,
    sail2_concurrency_interfaceTheory.pure_early_return_def,
    leading_zeros_def] >>
  `n < dimindex(:α) ∧ n < dimindex(:64)` by decide_tac >>
  simp[vec_of_bits_at, wordsTheory.word_bit_def, wordsTheory.w2w] >>
  Cases_on `w ' n` >> gvs[sail2_concurrency_interfaceTheory.either_bind_def,
    sail2_concurrency_interfaceTheory.pure_early_return_def] >>
  REWRITE_TAC[arithmeticTheory.ADD1, GSYM integerTheory.INT_ADD] >> intLib.ARITH_TAC
QED

Theorem count_leading_zero_bits[local]:
  dimindex(:α) ≤ 64 ⇒
  CountLeadingZeroBits (w : α word) = &(leading_zeros (dimindex(:α)) (w2w w))
Proof
  strip_tac >>
  asm_simp_tac (srw_ss() ++ wordsLib.SIZES_ss)
    [armv9_p1Theory.CountLeadingZeroBits_def, armv9_p1Theory.HighestSetBit_def,
     wordsTheory.word_len_def, LET_THM, highest_set_bit_loop] >> intLib.ARITH_TAC
QED

Theorem count_leading_zero_bits_word:
  CountLeadingZeroBits (w : α word) =
    if dimindex(:α) ≤ 64 then &(leading_zeros (dimindex(:α)) (w2w w))
    else &dimindex(:α) - (HighestSetBit w + 1)
Proof
  Cases_on `dimindex(:α) ≤ 64` >>
  simp[count_leading_zero_bits, armv9_p1Theory.CountLeadingZeroBits_def, wordsTheory.word_len_def]
QED

Theorem leading_zeros_cong[local]:
  (∀i. i < k ⇒ word_bit i x = word_bit i y) ⇒ leading_zeros k x = leading_zeros k y
Proof
  Induct_on `k` >> simp[leading_zeros_def] >> strip_tac >>
  `word_bit k x = word_bit k y` by metis_tac[prim_recTheory.LESS_SUC_REFL] >>
  `∀i. i < k ⇒ word_bit i x = word_bit i y`
    by metis_tac[LESS_TRANS, prim_recTheory.LESS_SUC_REFL] >>
  simp[]
QED

Theorem clear_top_xor[local]:
  dimindex(:α) ≤ 64 ⇒
  leading_zeros (dimindex(:α)) (w2w ((w : α word) >>> 1 ??
    update_vec_dec w (&dimindex(:α) - 1) B0)) =
  SUC (leading_zeros (dimindex(:α) - 1) (w2w (w ?? w >>> 1)))
Proof
  strip_tac >>
  `0 < dimindex(:α)` by simp[] >>
  `&dimindex(:α) - 1 = &(dimindex(:α) - 1) : int` by intLib.ARITH_TAC >>
  simp[sail2_operators_mwordsTheory.update_vec_dec_def,
       sail2_operators_mwordsTheory.update_vec_dec_maybe_def,
       sail2_valuesTheory.update_mword_dec_def, sail2_valuesTheory.update_mword_bool_dec_def,
       sail2_valuesTheory.maybe_failwith_def, EVAL ``bool_of_bitU B0``,
       sail2_valuesTheory.nat_of_int_def] >>
  `dimindex(:α) = SUC (dimindex(:α) - 1)` by decide_tac >>
  qpat_x_assum `dimindex(:α) = SUC _`
    (fn th => CONV_TAC (LHS_CONV (RATOR_CONV (RAND_CONV (REWR_CONV th))))) >>
  simp[leading_zeros_def] >>
  `dimindex(:α) - 1 < dimindex(:α) ∧ dimindex(:α) - 1 < 64 ∧
    dimindex(:α) - 1 + 1 = dimindex(:α)` by decide_tac >>
  `dimindex(:α) - 1 < dimindex(:64)` by simp[] >>
  asm_simp_tac (srw_ss() ++ wordsLib.SIZES_ss ++ fcpLib.FCP_ss)
    [wordsTheory.word_bit_def, wordsTheory.w2w, wordsTheory.word_xor_def,
     wordsTheory.word_lsr_def, fcpTheory.FCP_UPDATE_def] >>
  irule leading_zeros_cong >> rpt strip_tac >>
  `i < dimindex(:α) ∧ i < 64 ∧ dimindex(:α) - 1 ≠ i` by decide_tac >>
  `i < dimindex(:64)` by simp[] >>
  asm_simp_tac (srw_ss() ++ wordsLib.SIZES_ss ++ fcpLib.FCP_ss)
    [wordsTheory.word_bit_def, wordsTheory.w2w, wordsTheory.word_xor_def,
     fcpTheory.FCP_UPDATE_def, EQ_SYM_EQ]
QED

Theorem count_leading_sign_bits_word:
  CountLeadingSignBits (w : α word) =
    if dimindex(:α) ≤ 64 then &(leading_zeros (dimindex(:α) - 1) (w2w (w ?? w >>> 1)))
    else CountLeadingZeroBits (w >>> 1 ?? update_vec_dec w (&dimindex(:α) - 1) B0) - 1
Proof
  Cases_on `dimindex(:α) ≤ 64` >>
  simp[armv9_p25Theory.CountLeadingSignBits_def, wordsTheory.word_len_def, LET_THM,
       sail2_operators_mwordsTheory.shiftr_def, sail2_operators_mwordsTheory.xor_vec_def,
       sail2_operatorsTheory.shiftr_mword_def, sail2_valuesTheory.nat_of_int_def,
       count_leading_zero_bits_word, clear_top_xor] >>
  REWRITE_TAC[ADD1, GSYM integerTheory.INT_ADD] >> intLib.ARITH_TAC
QED

Theorem index_list_up:
  ∀k. index_list (&k) (&(k + n) - 1) 1 = GENLIST (λj. &(k + j)) n
Proof
  Induct_on `n` >> gen_tac >-
    (`¬(&k ≤ &k - 1 : int)` by intLib.ARITH_TAC >>
     ONCE_REWRITE_TAC[sail2_valuesAuxiliaryTheory.index_list_rw] >> simp[]) >>
  ONCE_REWRITE_TAC[sail2_valuesAuxiliaryTheory.index_list_rw, GENLIST_CONS] >>
  `(&k : int) ≤ &(k + SUC n) - 1`
    by (REWRITE_TAC[ADD1, GSYM integerTheory.INT_ADD] >> intLib.ARITH_TAC) >>
  `&k + 1 = &(SUC k) : int` by simp[ADD1, integerTheory.INT_ADD] >>
  `k + SUC n = SUC k + n` by decide_tac >>
  qpat_x_assum `∀k. index_list _ _ _ = _` (mp_tac o Q.SPEC `SUC k`) >>
  simp[combinTheory.o_DEF, ADD1, AC ADD_ASSOC ADD_COMM, GENLIST_FUN_EQ] >> decide_tac
QED

Theorem foreach_foldl:
  ∀acc. foreach xs acc f = FOLDL (λa x. f x a) acc xs
Proof
  Induct_on `xs` >> simp[Once sail2_valuesTheory.foreach_def]
QED

Theorem access_vec_dec_in_range[local]:
  n < dimindex(:α) ⇒ access_vec_dec (w : α word) (&n) = bitU_of_bool (word_bit n w)
Proof
  strip_tac >>
  `&dimindex(:α) - 1 - &n = &(dimindex(:α) - 1 - n) : int` by intLib.ARITH_TAC >>
  `dimindex(:α) - 1 - (dimindex(:α) - 1 - n) = n ∧
    dimindex(:α) - 1 - n < dimindex(:α)` by decide_tac >>
  simp[access_vec_dec_word, sail2_valuesTheory.nat_of_int_def, wordsTheory.word_bit_def]
QED

Theorem bit_count_fold[local]:
  ∀n (acc:int). n ≤ dimindex(:α) ⇒
    FOLDL
      (λacc i. if (vec_of_bits [access_vec_dec (w:α word) i] : word1) = 1w
                then acc + 1 else acc)
      acc (GENLIST (λi. &i) n) =
    acc + &bit_count_upto n w
Proof
  Induct >- simp[wordsTheory.bit_count_upto_0] >>
  rpt strip_tac >>
  `n < dimindex(:α) ∧ n ≤ dimindex(:α)` by decide_tac >>
  asm_simp_tac bool_ss
    [GENLIST, SNOC_APPEND, rich_listTheory.FOLDL_APPEND, FOLDL,
     access_vec_dec_in_range, wordsTheory.bit_count_upto_SUC] >>
  `(w:α word) ' n ⇔ word_bit n w` by
    asm_simp_tac bool_ss [wordsTheory.word_bit_thm] >>
  ASM_REWRITE_TAC [] >>
  Cases_on `word_bit n w` >>
  simp[GSYM integerTheory.INT_ADD, v2w_T, v2w_F,
       sail2_valuesTheory.bitU_of_bool_def,
       EVAL ``(vec_of_bits [B0] : word1)``, EVAL ``(vec_of_bits [B1] : word1)``] >>
  POP_ASSUM_LIST (K ALL_TAC) >> intLib.ARITH_TAC
QED

Theorem bit_count_word:
  BitCount (w:α word) = &bit_count w
Proof
  `index_list 0 (&dimindex(:α) - 1) 1 = GENLIST (λi. &i) (dimindex(:α))` by
    (mp_tac (Q.SPEC `0` (Q.INST [`n` |-> `dimindex(:α)`] index_list_up)) >> simp[]) >>
  simp[armv9_p1Theory.BitCount_def, wordsTheory.word_len_def, LET_THM,
       foreach_foldl, bit_count_fold, wordsTheory.bit_count_def]
QED

Theorem reverse_update[local]:
  n < dimindex(:α) ⇒
  update_vec_dec (out : α word) (&dimindex(:α) - &n - 1)
    (Bit (vec_of_bits [access_vec_dec (w : α word) (&n)] : word1)) =
  $:+ (dimindex(:α) - 1 - n) (word_bit n w) out
Proof
  strip_tac >>
  `&dimindex(:α) - &n - 1 = &(dimindex(:α) - 1 - n) : int` by intLib.ARITH_TAC >>
  simp[access_vec_dec_in_range] >>
  Cases_on `word_bit n w` >>
  simp[sail2_operators_mwordsTheory.update_vec_dec_def,
       sail2_operators_mwordsTheory.update_vec_dec_maybe_def,
       sail2_valuesTheory.update_mword_dec_def, sail2_valuesTheory.update_mword_bool_dec_def,
       sail2_valuesTheory.maybe_failwith_def, sail2_valuesTheory.bitU_of_bool_def,
       sail2_valuesTheory.nat_of_int_def,
       EVAL ``bool_of_bitU (Bit (vec_of_bits [B0] : word1))``,
       EVAL ``bool_of_bitU (Bit (vec_of_bits [B1] : word1))``]
QED

Theorem reverse_fold[local]:
  n ≤ dimindex(:α) ∧ k < dimindex(:α) ⇒
  FOLDL
    (λ(out : α word) i. update_vec_dec out (&dimindex(:α) - i - 1)
      (Bit (vec_of_bits [access_vec_dec (w : α word) i] : word1)))
    acc (GENLIST (λi. &i) n) ' k =
  if dimindex(:α) - 1 - k < n then w ' (dimindex(:α) - 1 - k) else acc ' k
Proof
  Induct_on `n` >- simp[] >>
  SIMP_TAC bool_ss [GENLIST, SNOC_APPEND, rich_listTheory.FOLDL_APPEND, FOLDL] >>
  strip_tac >>
  `n < dimindex(:α) ∧ n ≤ dimindex(:α) ∧ n ≤ dimindex(:α) - 1` by decide_tac >>
  asm_simp_tac (bool_ss ++ fcpLib.FCP_ss)
    [reverse_update, fcpTheory.FCP_UPDATE_def, wordsTheory.word_bit_def] >>
  `dimindex(:α) - 1 - n = k ⇔ dimindex(:α) - 1 - k = n` by decide_tac >>
  Cases_on `dimindex(:α) - 1 - k < n` >>
  Cases_on `dimindex(:α) - 1 - k = n` >>
  ASM_SIMP_TAC bool_ss [DECIDE ``j < SUC n ⇔ j < n ∨ j = n``] >>
  decide_tac
QED

Theorem reverse_foreach_word[local]:
  foreach (index_list 0 (&dimindex(:α) - 1) 1) (acc : α word)
    (λi out. update_vec_dec out (&dimindex(:α) - i - 1)
      (Bit (vec_of_bits [access_vec_dec (w : α word) i] : word1))) = word_reverse w
Proof
  `index_list 0 (&dimindex(:α) - 1) 1 = GENLIST (λi. &i) (dimindex(:α))` by
    (mp_tac (Q.SPEC `0` (Q.INST [`n` |-> `dimindex(:α)`] index_list_up)) >> simp[]) >>
  simp[foreach_foldl, GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >>
  rpt strip_tac >>
  `dimindex(:α) - 1 - x < dimindex(:α)` by decide_tac >>
  asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss) [reverse_fold, wordsTheory.word_reverse_def]
QED

Theorem bit_reverse_word:
  BitReverse (w : α word) = returnS (word_reverse w)
Proof
  simp[armv9_p3Theory.BitReverse_def, LET_THM, wordsTheory.word_len_def,
       reverse_foreach_word, undefined_overrideTheory.undefined_bitvector0_def,
       sail2_concurrency_interfaceTheory.bind_def, FUN_EQ_THM,
       sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def,
       pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY]
QED

Theorem execute_rbit_word =
  SIMP_RULE bool_ss [LET_THM, size_itself_dimindex, reverse_foreach_word,
    intLib.ARITH_PROVE ``(x : int) - 1 - i = x - i - 1``]
    armv9_p30Theory.execute_aarch64_instrs_integer_arithmetic_rbit_def

(* For 32- and 64-bit scalar operands, extension followed by a left shift. *)
Theorem bind_return_fail:
  bindS (returnS v) f = f v ∧ bindS (failS msg) f = failS msg
Proof
  simp[FUN_EQ_THM, sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.returnS_def,
       sail2_state_monadTheory.failS_def, pred_setTheory.BIGUNION_INSERT,
       pred_setTheory.BIGUNION_EMPTY]
QED

Theorem foreach_pure:
  ∀xs initial action combine.
    (∀i acc. MEM i xs ⇒ action i acc = returnS (combine acc i)) ⇒
    foreachM xs initial action = returnS (FOLDL combine initial xs)
Proof
  Induct >>
  ONCE_REWRITE_TAC [foreachM_rw] >>
  simp[sail2_concurrency_interfaceTheory.bind_def] >>
  rpt strip_tac >>
  `action h initial = returnS (combine initial h)` by simp[] >>
  asm_rewrite_tac [bind_return_fail] >>
  BETA_TAC >>
  first_x_assum irule >>
  metis_tac []
QED

Theorem bit_w2n[local]:
  i < dimindex(:α) ⇒ BIT i (w2n (w : α word)) = w ' i
Proof
  strip_tac >>
  mp_tac (Q.INST [`n` |-> `w2n (w : α word)`, `i` |-> `i`]
    (SPEC_ALL wordsTheory.word_index)) >>
  simp[]
QED

Theorem extend_reg_word64:
  (ExtendReg r t shift 64 : (regstate,word64,exception) monadS) =
    if 0 ≤ shift ∧ shift ≤ 4 then
      bindS (X_read r 64) (λ(w : word64).
        returnS (extend_reg
          (case t of ExtendType_UXTB => 0w | ExtendType_UXTH => 1w
             | ExtendType_UXTW => 2w | ExtendType_UXTX => 3w
             | ExtendType_SXTB => 4w | ExtendType_SXTH => 5w
             | ExtendType_SXTW => 6w | ExtendType_SXTX => 7w)
          w << nat_of_int shift))
    else failS "src/v8_base.sail:35743.34-35743.35"
Proof
  reverse (Cases_on `0 ≤ (shift : int) ∧ shift ≤ 4`) >-
    simp[armv9_p7Theory.ExtendReg_def,
         integerTheory.int_ge, sail2_concurrency_interfaceTheory.bind_def,
         sail2_state_monadTheory.assert_expS_def, bind_return_fail] >>
  `(shift : int) = 0 ∨ shift = 1 ∨ shift = 2 ∨ shift = 3 ∨ shift = 4` by intLib.ARITH_TAC >>
  fs[] >> Cases_on `t` >>
  simp[armv9_p7Theory.ExtendReg_def, integerTheory.int_ge, integerTheory.INT_MIN,
       sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.assert_expS_def,
       undefined_overrideTheory.undefined_bool0_def, undefined_overrideTheory.undefined_int0_def,
       combinTheory.I_THM, bind_return_fail, extend_reg_def] >>
  AP_TERM_TAC >> CONV_TAC (REWR_CONV FUN_EQ_THM) >> gen_tac >> BETA_TAC >>
  simp[armv9_p1Theory.place_subrange_def, armv9_p1Theory.place_subrange_signed_def,
       armv9_p1Theory.place_slice_signed_def, armv9_p1Theory.sext_slice_def,
       armv9_p1Theory.slice_mask_def, armv9_p1Theory.sail_mask_def,
       armv9_p1Theory.sail_ones_def, sail2_operators_mwordsTheory.zeros_def,
       sail2_operators_mwordsTheory.extz_vec_def, sail2_operators_mwordsTheory.exts_vec_def,
       sail2_operators_mwordsTheory.and_vec_def, sail2_operators_mwordsTheory.not_vec_def,
       sail2_operators_mwordsTheory.sub_vec_def, sail2_operators_mwordsTheory.shiftr_def,
       sail2_operators_mwordsTheory.shiftl_def, sail2_operators_mwordsTheory.arith_shiftr_def,
       sail2_operatorsTheory.shiftr_mword_def, sail2_operatorsTheory.shiftl_mword_def,
       sail2_operatorsTheory.arith_shiftr_mword_def, sail2_valuesTheory.nat_of_int_def,
       wordsTheory.word_len_def, armv9_p1Theory.id_def,
       sail2_operators_mwordsTheory.zero_extend_def, sail2_operators_mwordsTheory.vector_truncate_def,
       sail2_valuesTheory.int_of_mword_def, lemTheory.w2ui_def,
       wordsTheory.w2w_n2w, wordsTheory.w2n_n2w, integer_wordTheory.i2w_pos, bind_return_fail] >>
  AP_TERM_TAC >> blastLib.BBLAST_TAC >> simp[bit_w2n]
QED

Theorem extend_reg_word32:
  (ExtendReg r t shift 32 : (regstate,word32,exception) monadS) =
    if 0 ≤ shift ∧ shift ≤ 4 then
      bindS (X_read r 32) (λ(w : word32).
        returnS (w2w (extend_reg
          (case t of ExtendType_UXTB => 0w | ExtendType_UXTH => 1w
             | ExtendType_UXTW => 2w | ExtendType_UXTX => 3w
             | ExtendType_SXTB => 4w | ExtendType_SXTH => 5w
             | ExtendType_SXTW => 6w | ExtendType_SXTX => 7w)
          (w2w w) << nat_of_int shift) : word32))
    else failS "src/v8_base.sail:35743.34-35743.35"
Proof
  reverse (Cases_on `0 ≤ (shift : int) ∧ shift ≤ 4`) >-
    simp[armv9_p7Theory.ExtendReg_def,
         integerTheory.int_ge, sail2_concurrency_interfaceTheory.bind_def,
         sail2_state_monadTheory.assert_expS_def, bind_return_fail] >>
  `(shift : int) = 0 ∨ shift = 1 ∨ shift = 2 ∨ shift = 3 ∨ shift = 4` by intLib.ARITH_TAC >>
  fs[] >> Cases_on `t` >>
  simp[armv9_p7Theory.ExtendReg_def, integerTheory.int_ge, integerTheory.INT_MIN,
       sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.assert_expS_def,
       undefined_overrideTheory.undefined_bool0_def, undefined_overrideTheory.undefined_int0_def,
       combinTheory.I_THM, bind_return_fail, extend_reg_def] >>
  AP_TERM_TAC >> CONV_TAC (REWR_CONV FUN_EQ_THM) >> gen_tac >> BETA_TAC >>
  simp[armv9_p1Theory.place_subrange_def, armv9_p1Theory.place_subrange_signed_def,
       armv9_p1Theory.place_slice_signed_def, armv9_p1Theory.sext_slice_def,
       armv9_p1Theory.slice_mask_def, armv9_p1Theory.sail_mask_def,
       armv9_p1Theory.sail_ones_def, sail2_operators_mwordsTheory.zeros_def,
       sail2_operators_mwordsTheory.extz_vec_def, sail2_operators_mwordsTheory.exts_vec_def,
       sail2_operators_mwordsTheory.and_vec_def, sail2_operators_mwordsTheory.not_vec_def,
       sail2_operators_mwordsTheory.sub_vec_def, sail2_operators_mwordsTheory.shiftr_def,
       sail2_operators_mwordsTheory.shiftl_def, sail2_operators_mwordsTheory.arith_shiftr_def,
       sail2_operatorsTheory.shiftr_mword_def, sail2_operatorsTheory.shiftl_mword_def,
       sail2_operatorsTheory.arith_shiftr_mword_def, sail2_valuesTheory.nat_of_int_def,
       wordsTheory.word_len_def, armv9_p1Theory.id_def,
       sail2_operators_mwordsTheory.zero_extend_def, sail2_operators_mwordsTheory.vector_truncate_def,
       sail2_valuesTheory.int_of_mword_def, lemTheory.w2ui_def,
       wordsTheory.w2w_n2w, wordsTheory.w2n_n2w, integer_wordTheory.i2w_pos, bind_return_fail] >>
  AP_TERM_TAC >> blastLib.BBLAST_TAC >> simp[bit_w2n]
QED

(* Use the word equations in scalar ADD/SUB. Memory execution uses the
   generated ExtendReg equation for its register-offset address. *)
fun execute_add_extend_word ty width word =
  let
    val def = armv9_p25Theory.execute_aarch64_instrs_integer_arithmetic_add_sub_extendedreg_def
    val sized = INST_TYPE (map (fn v => v |-> ty) (type_vars_in_term (concl def))) def
  in
    SIMP_RULE bool_ss [LET_THM, size_itself_dimindex, width, word] sized
  end

Theorem execute_add_extend64_word =
  execute_add_extend_word ``:64`` (EVAL ``&dimindex(:64) : int``) extend_reg_word64

Theorem execute_add_extend32_word =
  execute_add_extend_word ``:32`` (EVAL ``&dimindex(:32) : int``) extend_reg_word32

(* DecodeBitMasks uses the same rotation and replication as the ISA. *)
Theorem repeat_natural[local]:
  repeat xs (&n) = FLAT (REPLICATE n xs)
Proof
  Induct_on `n` >- simp[Once sail2_valuesAuxiliaryTheory.repeat_rw] >>
  `&(SUC n) - 1 = &n : int` by
    (REWRITE_TAC[arithmeticTheory.ADD1, GSYM integerTheory.INT_ADD] >> intLib.ARITH_TAC) >>
  simp[Once sail2_valuesAuxiliaryTheory.repeat_rw, arithmeticTheory.ADD1,
       integerTheory.INT_LE]
QED

Theorem shift_int_pow2[local]:
  shl_int 1 (&n) = &(2 ** n)
Proof
  Induct_on `n` >- simp[Once sail2_valuesAuxiliaryTheory.shl_int_rw] >>
  `&(SUC n) - 1 = &n : int` by
    (REWRITE_TAC[ADD1, GSYM integerTheory.INT_ADD] >> intLib.ARITH_TAC) >>
  simp[Once sail2_valuesAuxiliaryTheory.shl_int_rw, integerTheory.int_gt, integerTheory.INT_LT,
       arithmeticTheory.EXP, integerTheory.INT_MUL]
QED

Theorem replicate_snoc[local]:
  REPLICATE (SUC n) x = REPLICATE n x ++ [x]
Proof
  Induct_on `n` >- simp[] >>
  ONCE_REWRITE_TAC[rich_listTheory.REPLICATE] >> ASM_REWRITE_TAC[listTheory.APPEND]
QED

Theorem replicate_bits_word[local]:
  (replicate_bits (w : α word) (&n) : word64) = replicate (dimindex(:α)) n (w2w w)
Proof
  REWRITE_TAC[sail2_operators_mwordsTheory.replicate_bits_def, repeat_natural] >>
  Induct_on `n` >- simp[arm64IsaTheory.replicate_def, v2w_NIL] >>
  `(v2w (w2v w) : word64) = w2w w`
    by (mp_tac (Q.SPEC `w2v w` (INST_TYPE [beta |-> ``:64``] w2w_v2w)) >>
        simp[v2w_w2v, length_w2v, fixwidth_id_imp, v2w_fixwidth] >>
        IF_CASES_TAC >> simp[fixwidth_id_imp, length_w2v,
          SIMP_RULE (srw_ss()) [] (INST_TYPE [alpha |-> ``:64``] v2w_fixwidth)]) >>
  simp[Once replicate_snoc, arm64IsaTheory.replicate_def, v2w_append, length_w2v] >>
  CONV_TAC (LHS_CONV (REWR_CONV wordsTheory.WORD_OR_COMM)) >> REFL_TAC
QED

Theorem low_mask_widen[local]:
  k ≤ dimindex(:α) ∧ k ≤ 64 ⇒
  (w2w ((1w << k) - 1w : α word) : word64) = low_mask k
Proof
  strip_tac >>
  simp_tac bool_ss [low_mask_def, GSYM wordsTheory.WORD_EQ] >> rpt strip_tac >>
  asm_simp_tac bool_ss [wordsTheory.word_bit_def, wordsTheory.w2w] >>
  Cases_on `x < dimindex(:α)` >>
  asm_simp_tac bool_ss [wordsTheory.SHIFT_1_SUB_1] >>
  decide_tac
QED

Theorem replicate_bits_low32[local]:
  n * dimindex(:α) = 32 ⇒
  (replicate_bits (w : α word) (&n) : word32) =
  w2w (replicate (dimindex(:α)) (n + n) (w2w w))
Proof
  strip_tac >>
  `∀(x : word32). x << 32 = 0w` by
    (gen_tac >> irule wordsTheory.LSL_LIMIT >> simp[]) >>
  simp[GSYM replicate_bits_word, sail2_operators_mwordsTheory.replicate_bits_def,
       repeat_natural, w2w_v2w,
       SIMP_RULE (srw_ss()) [] (INST_TYPE [alpha |-> ``:32``] v2w_fixwidth)] >>
  ASM_SIMP_TAC (bool_ss ++ wordsLib.SIZES_ss)
    [arithmeticTheory.TIMES2, GSYM rich_listTheory.REPLICATE_APPEND, FLAT_APPEND, v2w_append,
     rich_listTheory.LENGTH_FLAT_REPLICATE, length_w2v,
     wordsTheory.WORD_OR_CLAUSES]
QED

Theorem rotate_element_widen[local]:
  n < dimindex(:α) ∧ dimindex(:α) ≤ 64 ⇒
  (w2w ((w : α word) #>> n) : word64) =
  ((w2w w >>> n) || (w2w w << (dimindex(:α) - n))) && low_mask (dimindex(:α))
Proof
  strip_tac >>
  simp_tac bool_ss [word_ror_alt, LET_THM] >>
  asm_simp_tac bool_ss [arithmeticTheory.LESS_MOD,
                         GSYM wordsTheory.WORD_w2w_OVER_BITWISE] >>
  simp_tac bool_ss [GSYM wordsTheory.WORD_EQ] >> rpt strip_tac >>
  `x < 64` by fs[] >>
  `(low_mask (dimindex(:α))) ' x ⇔ x < dimindex(:α)` by
    asm_simp_tac bool_ss [low_mask_def, wordsTheory.SHIFT_1_SUB_1] >>
  Cases_on `x < dimindex(:α)` >>
  asm_simp_tac (bool_ss ++ fcpLib.FCP_ss)
    [wordsTheory.word_bit_def, wordsTheory.w2w, wordsTheory.word_lsr_def,
     wordsTheory.word_lsl_def, wordsTheory.word_or_def, wordsTheory.word_and_def, EQ_SYM_EQ] >>
  `x - (dimindex(:α) - n) < dimindex(:α) ∧
    x - (dimindex(:α) - n) < dimindex(:64)` by (fs[] >> decide_tac) >>
  Cases_on `x + n < dimindex(:α)` >-
    (`x + n < dimindex(:64)` by (fs[] >> decide_tac) >>
     asm_simp_tac (bool_ss ++ fcpLib.FCP_ss) [wordsTheory.w2w, AC DISJ_ASSOC DISJ_COMM]) >>
  Cases_on `x + n < dimindex(:64)` >>
  asm_simp_tac (bool_ss ++ fcpLib.FCP_ss) [wordsTheory.w2w, AC DISJ_ASSOC DISJ_COMM]
QED

Theorem bitmask_levels[local]:
  w2n ((w : word6) && 1w) = w2n w MOD 2 ∧
  w2n (w && 3w) = w2n w MOD 4 ∧
  w2n (w && 7w) = w2n w MOD 8 ∧
  w2n (w && 15w) = w2n w MOD 16 ∧
  w2n (w && 31w) = w2n w MOD 32 ∧
  w2n (w && 63w) = w2n w MOD 64
Proof
  wordsLib.Cases_on_word_value `w` >> EVAL_TAC
QED

Theorem bitmask_highest[local]:
  HighestSetBit (concat_vec (N : word1) (not_vec (imms : word6)) : word7) =
  if N = 0w ∧ imms = 63w then -1 else &bit_mask_len (N = 1w) imms
Proof
  `∀w : word7. HighestSetBit w = 6 - &(leading_zeros 7 (w2w w))` by
    (gen_tac >> mp_tac (Q.SPEC `w:word7` (GEN_ALL (INST_TYPE
      [alpha |-> ``:7``] count_leading_zero_bits_word))) >>
     simp[Once armv9_p1Theory.CountLeadingZeroBits_def, wordsTheory.word_len_def] >>
     intLib.ARITH_TAC) >>
  ASM_REWRITE_TAC[] >> wordsLib.Cases_on_word_value `N` >>
  wordsLib.Cases_on_word_value `imms` >> EVAL_TAC
QED

Theorem mask_delta[local]:
  r < dimword(:α) ⇒
  w2n (i2w (&s - &r) : α word) = (s + dimword(:α) - r) MOD dimword(:α)
Proof
  strip_tac >>
  qmatch_goalsub_abbrev_tac `s + m - r` >>
  `0 < m` by simp[Abbr `m`] >>
  `m ≠ 0 ∧ (&m : int) ≠ 0` by simp[arithmeticTheory.NOT_ZERO_LT_ZERO] >>
  `&(s + m - r) = 1 * &m + (&s - &r) : int` by
    (simp[integerTheory.INT_SUB, GSYM integerTheory.INT_ADD] >> intLib.ARITH_TAC) >>
  `(&s - &r) % &m = &((s + m - r) MOD m)` by
    (mp_tac (Q.SPECL [`s + m - r`, `m`] integerTheory.INT_MOD) >>
     asm_simp_tac bool_ss [GSYM arithmeticTheory.NOT_ZERO_LT_ZERO,
       integerTheory.INT_MOD_ADD_MULTIPLES]) >>
  `&w2n (i2w (&s - &r) : α word) = (&s - &r) % &m` by
    simp[integer_wordTheory.w2n_i2w, Abbr `m`] >>
  `&w2n (i2w (&s - &r) : α word) = &((s + m - r) MOD m) : int` by metis_tac[] >>
  pop_assum mp_tac >> simp[integerTheory.INT_INJ]
QED

Theorem zext_ones_word[local]:
  k ≤ dimindex(:α) ⇒
  (zext_ones (&dimindex(:α)) (&k) : α word) = (1w << k) - 1w
Proof
  strip_tac >>
  `&dimindex(:α) - &k = &(dimindex(:α) - k) : int` by simp[integerTheory.INT_SUB] >>
  `(sw2sw (1w : word1) : α word) = -1w` by
    (SUBST1_TAC (blastLib.BBLAST_PROVE ``(1w : word1) = -1w``) >>
     rewrite_tac[wordsTheory.sw2sw_word_T]) >>
  simp[armv9_p1Theory.zext_ones_def, sail2_operators_mwordsTheory.exts_vec_def,
       sail2_operators_mwordsTheory.shiftr_def, sail2_operatorsTheory.shiftr_mword_def,
       sail2_valuesTheory.nat_of_int_def] >>
  simp[GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >> rpt strip_tac >>
  `x + (dimindex(:α) - k) < dimindex(:α) ⇔ x < k` by decide_tac >>
  Cases_on `x + (dimindex(:α) - k) < dimindex(:α)` >>
  ASM_SIMP_TAC (bool_ss ++ fcpLib.FCP_ss)
    [wordsTheory.word_lsr_def, wordsTheory.WORD_NEG_1_T,
     SIMP_RULE bool_ss [wordsTheory.word_sub_def] wordsTheory.SHIFT_1_SUB_1] >>
  decide_tac
QED

Theorem mask_levels_word[local]:
  0 < k ∧ k ≤ 6 ⇒
  w2n ((w : word6) && ((1w << k) - 1w)) = w2n w MOD 2 ** k
Proof
  strip_tac >>
  `k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6` by decide_tac >>
  gvs[bitmask_levels, EVAL ``(1w << 1) - 1w : word6``,
      EVAL ``(1w << 2) - 1w : word6``, EVAL ``(1w << 3) - 1w : word6``,
      EVAL ``(1w << 4) - 1w : word6``, EVAL ``(1w << 5) - 1w : word6``,
      EVAL ``(1w << 6) - 1w : word6``] >>
  ONCE_REWRITE_TAC[wordsTheory.WORD_AND_COMM] >>
  REWRITE_TAC[bitmask_levels] >>
  mp_tac (Q.SPEC `w:word6` (GEN_ALL
    (INST_TYPE [alpha |-> ``:6``] wordsTheory.w2n_lt))) >> simp[]
QED

Theorem decode_bit_masks_core_formula[local]:
  0 < dimindex(:α) ∧ dimindex(:α) ≤ 6 ∧ dimindex(:β) = 2 ** dimindex(:α) ∧
  dimindex(:β) ≤ m ∧ dimindex(:β) * (m DIV dimindex(:β)) = m ∧
  ¬(immediate ∧ w2n imms MOD dimindex(:β) = dimindex(:β) - 1) ⇒
  (DecodeBitMasks_core (len : α itself) (sz : β itself) N imms immr immediate (&m) :
    (regstate, γ word # γ word, exception) monadS) =
  returnS
    (replicate_bits
       (((1w << (w2n imms MOD dimindex(:β) + 1)) - 1w : β word) #>>
        (w2n immr MOD dimindex(:β))) (&(m DIV dimindex(:β))),
     replicate_bits
       ((1w << ((w2n imms MOD dimindex(:β) + dimindex(:β) - w2n immr MOD dimindex(:β))
        MOD dimindex(:β) + 1)) - 1w : β word) (&(m DIV dimindex(:β))))
Proof
  simp_tac bool_ss [LET_THM] >> strip_tac >>
  qabbrev_tac `k = dimindex(:α)` >> qabbrev_tac `e = dimindex(:β)` >>
  qabbrev_tac `s = w2n imms MOD e` >> qabbrev_tac `r = w2n immr MOD e` >>
  qabbrev_tac `d = (s + e - r) MOD e` >>
  `0 < e ∧ e ≠ 0` by simp[Abbr `e`, fcpTheory.DIMINDEX_NONZERO] >>
  `s < e ∧ r < e ∧ d < e` by simp[Abbr `s`, Abbr `r`, Abbr `d`] >>
  `s + 1 ≤ e ∧ d + 1 ≤ e` by decide_tac >>
  `dimword(:α) = e` by fs[wordsTheory.dimword_def, Abbr `k`] >>
  `(zext_ones 6 (&k) : word6) = (1w << k) - 1w` by
    simp[SIMP_RULE (srw_ss()) [] (INST_TYPE [alpha |-> ``:6``] zext_ones_word)] >>
  `w2n (imms && zext_ones 6 (&k)) = s ∧ w2n (immr && zext_ones 6 (&k)) = r` by
    asm_simp_tac bool_ss [mask_levels_word, Abbr `s`, Abbr `r`] >>
  `w2n (zext_ones 6 (&k) : word6) = e - 1` by
    (`k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6` by decide_tac >>
     gvs[wordsTheory.word_lsl_n2w, wordsTheory.word_sub_def,
         wordsTheory.word_2comp_n2w, wordsTheory.w2n_n2w]) >>
  `¬(immediate ∧ imms && (zext_ones 6 (&k) : word6) = zext_ones 6 (&k))` by
    metis_tac[] >>
  `w2n (integer_subrange (&s - &r) (&k - 1) 0 : α word) = d` by
    simp[integer_subrange_as_word, mask_delta, Abbr `k`, Abbr `d`] >>
  qpat_x_assum `(zext_ones 6 (&k) : word6) = _` (K ALL_TAC) >>
  qpat_x_assum `e = 2 ** k` (assume_tac o SYM) >>
  asm_simp_tac bool_ss [armv9_p25Theory.DecodeBitMasks_core_def, LET_THM,
    sail2_valuesTheory.size_itself_int_def, lem_machine_wordTheory.size_itself_def,
    GSYM (ASSUME ``Abbrev (k = dimindex(:α))`` |> REWRITE_RULE[markerTheory.Abbrev_def]),
    GSYM (ASSUME ``Abbrev (e = dimindex(:β))`` |> REWRITE_RULE[markerTheory.Abbrev_def]),
    armv9_p1Theory.id_def, shift_int_pow2, integerTheory.int_ge,
    sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.assert_expS_def,
    bind_return_fail,
    sail2_operators_mwordsTheory.and_vec_def, lemTheory.w2ui_def,
    integerTheory.INT_LE, integerTheory.INT_ADD, integerTheory.INT_DIV, integerTheory.INT_MUL,
    integerTheory.INT_INJ] >>
  asm_simp_tac bool_ss [ror_nonnegative, zext_ones_word, Abbr `e`]
QED

Theorem mask_len_bounds[local]:
  ∀b imms. bit_mask_len b imms ≤ (if b then 6 else 5)
Proof
  Cases >> gen_tac >> simp[bit_mask_len_def] >> rpt IF_CASES_TAC >> simp[]
QED

Theorem mask_len_zero[local]:
  bit_mask_len F 63w = 0
Proof
  EVAL_TAC
QED

Theorem mod_succ_bound[local]:
  0 < e ⇒ x MOD e + 1 ≤ e
Proof
  strip_tac >> `x MOD e < e` by simp[] >> decide_tac
QED

Theorem low_mask_mod_widen[local]:
  dimindex(:α) ≤ 64 ⇒
  (w2w ((1w << (x MOD dimindex(:α) + 1)) - 1w : α word) : word64) =
  low_mask (x MOD dimindex(:α) + 1)
Proof
  strip_tac >> irule low_mask_widen >>
  `x MOD dimindex(:α) + 1 ≤ dimindex(:α)` by simp[mod_succ_bound] >>
  decide_tac
QED

val low_mask_mod_sizes =
  map (fn ty => INST_TYPE [alpha |-> ty] low_mask_mod_widen
    |> SIMP_RULE (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss) [wordsTheory.word_sub_def])
    [``:2``, ``:4``, ``:8``, ``:16``, ``:32``, ``:64``];

val decode_mask_cores =
  map (fn (k, e) =>
         INST_TYPE [alpha |-> k, beta |-> e] decode_bit_masks_core_formula
         |> SIMP_RULE (bool_ss ++ wordsLib.SIZES_ss) [LET_THM])
    [(``:1``, ``:2``), (``:2``, ``:4``), (``:3``, ``:8``),
     (``:4``, ``:16``), (``:5``, ``:32``), (``:6``, ``:64``)];

Theorem decode_bit_masks64_ok[local]:
  bit_masks_ok (N = 1w) imms immediate ⇒
  (DecodeBitMasks N imms immr immediate 64 :
    (regstate, word64 # word64, exception) monadS) =
  returnS (bit_masks (N = 1w) imms immr)
Proof
  simp_tac bool_ss [bit_masks_ok_def, bit_masks_def, LET_THM] >> strip_tac >>
  qabbrev_tac `k = bit_mask_len (N = 1w) imms` >>
  `k ≤ 6` by (mp_tac (Q.SPECL [`(N : word1) = 1w`, `imms`] mask_len_bounds) >>
    simp[Abbr `k`] >> IF_CASES_TAC >> decide_tac) >>
  `¬(N = 0w ∧ imms = 63w)` by
    (strip_tac >> fs[Abbr `k`, mask_len_zero]) >>
  `HighestSetBit (concat_vec N (not_vec imms) : word7) = &k` by
    asm_simp_tac bool_ss [bitmask_highest, Abbr `k`] >>
  `k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6` by decide_tac >>
  gvs[armv9_p25Theory.DecodeBitMasks_def,
      sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.assert_expS_def,
      armv9_p1Theory.id_def, bind_return_fail, Abbr `k`] >>
  asm_simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss)
    (decode_mask_cores @ low_mask_mod_sizes @
     [bind_return_fail, LET_THM, wordsTheory.w2w_id, replicate_bits_word,
      rotate_element_widen, SIMP_RULE bool_ss [wordsTheory.word_sub_def] low_mask_widen,
      arithmeticTheory.MOD_LESS, mod_succ_bound,
      GSYM (SIMP_RULE bool_ss [wordsTheory.word_sub_def] low_mask_def)]) >>
  REWRITE_TAC (wordsTheory.word_sub_def :: low_mask_mod_sizes) >>
  REWRITE_TAC [GSYM (SIMP_RULE bool_ss [wordsTheory.word_sub_def] low_mask_def)] >>
  gvs[arithmeticTheory.MOD_LESS]
QED

Theorem decode_bit_masks32_ok[local]:
  bit_masks_ok F imms immediate ⇒
  (DecodeBitMasks 0w imms immr immediate 32 :
    (regstate, word32 # word32, exception) monadS) =
  returnS (w2w (FST (bit_masks F imms immr)), w2w (SND (bit_masks F imms immr)))
Proof
  simp_tac bool_ss [bit_masks_ok_def, bit_masks_def, LET_THM] >> strip_tac >>
  qabbrev_tac `k = bit_mask_len F imms` >>
  `k ≤ 5` by (mp_tac (Q.SPECL [`F`, `imms`] mask_len_bounds) >> simp[Abbr `k`]) >>
  `imms ≠ 63w` by
    (strip_tac >> fs[Abbr `k`, mask_len_zero]) >>
  `HighestSetBit (concat_vec (0w : word1) (not_vec imms) : word7) = &k` by
    asm_simp_tac bool_ss [bitmask_highest, Abbr `k`, EVAL ``(0w : word1) = 1w``] >>
  `k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5` by decide_tac >>
  gvs[armv9_p25Theory.DecodeBitMasks_def,
      sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.assert_expS_def,
      armv9_p1Theory.id_def, bind_return_fail, Abbr `k`] >>
  asm_simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss)
    (decode_mask_cores @ low_mask_mod_sizes @
     [bind_return_fail, LET_THM, wordsTheory.w2w_id, replicate_bits_low32,
      rotate_element_widen, SIMP_RULE bool_ss [wordsTheory.word_sub_def] low_mask_widen,
      arithmeticTheory.MOD_LESS, mod_succ_bound,
      GSYM (SIMP_RULE bool_ss [wordsTheory.word_sub_def] low_mask_def)]) >>
  REWRITE_TAC (wordsTheory.word_sub_def :: low_mask_mod_sizes) >>
  REWRITE_TAC [GSYM (SIMP_RULE bool_ss [wordsTheory.word_sub_def] low_mask_def)] >>
  gvs[arithmeticTheory.MOD_LESS]
QED

Theorem bind_throw:
  bindS (throwS e) f = throwS e
Proof
  simp[FUN_EQ_THM, sail2_state_monadTheory.bindS_def, sail2_state_monadTheory.throwS_def,
       pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY]
QED

Theorem mask_core_undefined[local]:
  0 < dimindex(:α) ∧ dimindex(:α) ≤ 6 ∧ 2 ** dimindex(:α) ≤ m ∧
  w2n imms MOD 2 ** dimindex(:α) = 2 ** dimindex(:α) - 1 ⇒
  (DecodeBitMasks_core (len : α itself) (esize : β itself) N imms immr T (&m) :
    (regstate, γ word # γ word, exception) monadS) = throwS (Error_Undefined ())
Proof
  strip_tac >>
  qabbrev_tac `k = dimindex(:α)` >>
  `(zext_ones 6 (&k) : word6) = (1w << k) - 1w` by
    simp[SIMP_RULE (srw_ss()) [] (INST_TYPE [alpha |-> ``:6``] zext_ones_word)] >>
  `w2n (imms && zext_ones 6 (&k)) = w2n imms MOD 2 ** k` by
    asm_simp_tac bool_ss [mask_levels_word] >>
  `w2n (zext_ones 6 (&k) : word6) = 2 ** k - 1` by
    (`k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6` by decide_tac >>
     gvs[wordsTheory.word_lsl_n2w, wordsTheory.word_sub_def,
         wordsTheory.word_2comp_n2w, wordsTheory.w2n_n2w]) >>
  `imms && zext_ones 6 (&k) = zext_ones 6 (&k)` by
    (ONCE_REWRITE_TAC[GSYM wordsTheory.w2n_11] >> ASM_REWRITE_TAC[]) >>
  qpat_x_assum `(zext_ones 6 (&k) : word6) = _` (K ALL_TAC) >>
  asm_simp_tac bool_ss [armv9_p25Theory.DecodeBitMasks_core_def, LET_THM,
    sail2_valuesTheory.size_itself_int_def, lem_machine_wordTheory.size_itself_def,
    GSYM (ASSUME ``Abbrev (k = dimindex(:α))`` |> REWRITE_RULE[markerTheory.Abbrev_def]),
    shift_int_pow2, integerTheory.int_ge, integerTheory.INT_LE,
    sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.assert_expS_def,
    sail2_operators_mwordsTheory.and_vec_def, bind_return_fail, bind_throw]
QED

val undefined_mask_cores =
  map (fn (k, e) =>
         INST_TYPE [alpha |-> k, beta |-> e] mask_core_undefined
         |> SIMP_RULE (bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss) [])
    [(``:1``, ``:2``), (``:2``, ``:4``), (``:3``, ``:8``),
     (``:4``, ``:16``), (``:5``, ``:32``), (``:6``, ``:64``)];

Theorem decode_bit_masks64_word:
  (DecodeBitMasks N imms immr immediate 64 :
    (regstate, word64 # word64, exception) monadS) =
  if bit_masks_ok (N = 1w) imms immediate then returnS (bit_masks (N = 1w) imms immr)
  else throwS (Error_Undefined ())
Proof
  Cases_on `bit_masks_ok (N = 1w) imms immediate` >- simp[decode_bit_masks64_ok] >>
  ASM_REWRITE_TAC[] >>
  qabbrev_tac `k = bit_mask_len (N = 1w) imms` >>
  `k ≤ 6` by (mp_tac (Q.SPECL [`(N : word1) = 1w`, `imms`] mask_len_bounds) >>
    simp[Abbr `k`] >> IF_CASES_TAC >> decide_tac) >>
  Cases_on `N = 0w ∧ imms = 63w` >-
    gvs[armv9_p25Theory.DecodeBitMasks_def, bitmask_highest,
        sail2_concurrency_interfaceTheory.bind_def, bind_throw] >>
  `HighestSetBit (concat_vec N (not_vec imms) : word7) = &k` by
    asm_simp_tac bool_ss [bitmask_highest, Abbr `k`] >>
  Cases_on `k = 0` >-
    gvs[armv9_p25Theory.DecodeBitMasks_def, sail2_concurrency_interfaceTheory.bind_def, bind_throw] >>
  `0 < k` by decide_tac >>
  `immediate ∧ w2n imms MOD 2 ** k = 2 ** k - 1` by
    (fs[bit_masks_ok_def, Abbr `k`] >> metis_tac[]) >>
  `k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6` by decide_tac >>
  gvs[armv9_p25Theory.DecodeBitMasks_def,
      sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.assert_expS_def,
      armv9_p1Theory.id_def, bind_return_fail, Abbr `k`] >>
  asm_simp_tac (bool_ss ++ numSimps.REDUCE_ss) (bind_throw :: undefined_mask_cores)
QED

Theorem decode_bit_masks32_word:
  (DecodeBitMasks N imms immr immediate 32 :
    (regstate, word32 # word32, exception) monadS) =
  if N = 1w then failS "src/lem-patches/DecodeBitMasks.sail:83.20-83.21"
  else if bit_masks_ok F imms immediate then
    returnS (w2w (FST (bit_masks F imms immr)), w2w (SND (bit_masks F imms immr)))
  else throwS (Error_Undefined ())
Proof
  wordsLib.Cases_on_word_value `N` >> simp[] >~
  [`DecodeBitMasks 1w _ _ _ _`] >-
    simp[armv9_p25Theory.DecodeBitMasks_def, bitmask_highest, bit_mask_len_def,
         sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.assert_expS_def,
         armv9_p1Theory.id_def, bind_return_fail] >>
  Cases_on `bit_masks_ok F imms immediate` >- simp[decode_bit_masks32_ok] >>
  ASM_REWRITE_TAC[] >>
  qabbrev_tac `k = bit_mask_len F imms` >>
  `k ≤ 5` by (mp_tac (Q.SPECL [`F`, `imms`] mask_len_bounds) >> simp[Abbr `k`]) >>
  Cases_on `imms = 63w` >-
    gvs[armv9_p25Theory.DecodeBitMasks_def, bitmask_highest,
        sail2_concurrency_interfaceTheory.bind_def, bind_throw] >>
  `HighestSetBit (concat_vec (0w : word1) (not_vec imms) : word7) = &k` by
    asm_simp_tac bool_ss [bitmask_highest, Abbr `k`, EVAL ``(0w : word1) = 1w``] >>
  Cases_on `k = 0` >-
    gvs[armv9_p25Theory.DecodeBitMasks_def, sail2_concurrency_interfaceTheory.bind_def, bind_throw] >>
  `0 < k` by decide_tac >>
  `immediate ∧ w2n imms MOD 2 ** k = 2 ** k - 1` by
    (fs[bit_masks_ok_def, Abbr `k`] >> metis_tac[]) >>
  `k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5` by decide_tac >>
  gvs[armv9_p25Theory.DecodeBitMasks_def,
      sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.assert_expS_def,
      armv9_p1Theory.id_def, bind_return_fail, Abbr `k`] >>
  asm_simp_tac (bool_ss ++ numSimps.REDUCE_ss) (bind_throw :: undefined_mask_cores)
QED

(* The logical-immediate operation writes the same four flags as LogicalReg. *)
fun logical_immediate_word ty width sub =
  let
    val msb = INST_TYPE [alpha |-> ty] vec_of_bits_msb |> SIMP_RULE (srw_ss()) []
    val def = armv9_p25Theory.execute_aarch64_instrs_integer_logical_immediate_def
    val sized = INST_TYPE (map (fn v => v |-> ty) (type_vars_in_term (concl def))) def
  in
    sized |> SPEC_ALL |> Q.INST [`datasize` |-> width]
          |> SIMP_RULE bool_ss
               [LET_THM, sub, msb, zero_flag_word, SIMP_RULE bool_ss [LET_THM] logical_flag_slices]
  end

Theorem execute_logical_immediate64_word =
  logical_immediate_word ``:64`` `64 : int` (EVAL ``64 - 1 : int``)

Theorem execute_logical_immediate32_word =
  logical_immediate_word ``:32`` `32 : int` (EVAL ``32 - 1 : int``)

Theorem replicate_sign64[local]:
  (replicate_bits (b : word1) 64 : word64) = if b = 1w then -1w else 0w
Proof
  wordsLib.Cases_on_word_value `b` >> EVAL_TAC
QED

Theorem replicate_sign32[local]:
  (replicate_bits (b : word1) 32 : word32) = if b = 1w then -1w else 0w
Proof
  wordsLib.Cases_on_word_value `b` >> EVAL_TAC
QED

(* Leave the sign bit symbolic while evaluating the register write. *)
Definition bitfield_sign_fill_def:
  bitfield_sign_fill n (w : α word) = if word_bit n w then -1w else 0w
End

Theorem bitfield_sign64:
  n < 64 ⇒
  (replicate_bits (vec_of_bits [access_vec_dec (w : word64) (&n)] : word1) 64 : word64) =
  bitfield_sign_fill n w
Proof
  simp[replicate_sign64, vec_of_bits_at, bitfield_sign_fill_def]
QED

Theorem bitfield_sign32:
  n < 32 ⇒
  (replicate_bits (vec_of_bits [access_vec_dec (w : word32) (&n)] : word1) 32 : word32) =
  bitfield_sign_fill n w
Proof
  simp[replicate_sign32, vec_of_bits_at, bitfield_sign_fill_def]
QED

(* The 32-bit sign fill applies only after the ASL range assertion. *)
Theorem execute_bitfield_sign32:
  execute_aarch64_instrs_integer_bitfield d 32 T inzero n r (&i) (tmask : word32) wmask =
  bindS (if inzero then returnS (Zeros 32 : word32) else X_read d 32) (λdst.
    bindS (X_read n 32) (λsrc.
      if i < 32 then
        X_set d 32
          ((bitfield_sign_fill i src && ¬tmask) ||
            (((dst && ¬wmask) || (ROR src r && wmask)) && tmask))
      else failS "src/instrs64.sail:2923.53-2923.54"))
Proof
  Cases_on `i < 32` >>
  asm_simp_tac (srw_ss()) [armv9_p25Theory.execute_aarch64_instrs_integer_bitfield_def,
    sail2_concurrency_interfaceTheory.bind_def, sail2_state_monadTheory.assert_expS_def,
    armv9_p1Theory.id_def, integerTheory.INT_LE, integerTheory.INT_LT,
    bitfield_sign32, bind_return_fail,
    sail2_operators_mwordsTheory.and_vec_def, sail2_operators_mwordsTheory.or_vec_def,
    sail2_operators_mwordsTheory.not_vec_def] >>
  simp[LET_THM, wordsTheory.WORD_AND_COMM]
QED

(* The generated CRC uses polynomial division from the most significant bit.
   Reflecting each accumulator gives the ISA's right-shift recurrence. *)
Theorem widen_lsr[local]:
  dimindex(:α) ≤ dimindex(:β) ⇒
  (w2w ((w : α word) >>> n) : β word) = w2w w >>> n
Proof
  strip_tac >> simp_tac bool_ss [GSYM wordsTheory.WORD_EQ] >> rpt strip_tac >>
  Cases_on `x + n < dimindex(:α)` >-
    (`x < dimindex(:α) ∧ x + n < dimindex(:β)` by decide_tac >>
     asm_simp_tac (bool_ss ++ fcpLib.FCP_ss)
       [wordsTheory.word_bit_def, wordsTheory.w2w, wordsTheory.word_lsr_def]) >>
  Cases_on `x < dimindex(:α)` >> Cases_on `x + n < dimindex(:β)` >>
  asm_simp_tac (bool_ss ++ fcpLib.FCP_ss)
    [wordsTheory.word_bit_def, wordsTheory.w2w, wordsTheory.word_lsr_def]
QED

Theorem widen_reverse[local]:
  dimindex(:α) ≤ dimindex(:β) ⇒
  word_reverse (w2w (w : α word) : β word) =
  w2w (word_reverse w) << (dimindex(:β) - dimindex(:α))
Proof
  strip_tac >> simp_tac bool_ss [GSYM wordsTheory.WORD_EQ] >> rpt strip_tac >>
  `dimindex(:β) - 1 - x < dimindex(:β)` by decide_tac >>
  `dimindex(:β) - 1 - x < dimindex(:α) ⇔ dimindex(:β) - dimindex(:α) ≤ x` by
    (assume_tac (INST_TYPE [alpha |-> ``:α``] fcpTheory.DIMINDEX_GT_0) >> decide_tac) >>
  Cases_on `dimindex(:β) - dimindex(:α) ≤ x` >>
  asm_simp_tac (bool_ss ++ fcpLib.FCP_ss)
    [wordsTheory.word_bit_def, wordsTheory.w2w, wordsTheory.word_reverse_def, wordsTheory.word_lsl_def] >>
  `x - (dimindex(:β) - dimindex(:α)) < dimindex(:β) ∧
    x - (dimindex(:β) - dimindex(:α)) < dimindex(:α) ∧
    dimindex(:α) - 1 - (x - (dimindex(:β) - dimindex(:α))) = dimindex(:β) - 1 - x`
    by decide_tac >>
  asm_simp_tac (bool_ss ++ fcpLib.FCP_ss) [wordsTheory.w2w, wordsTheory.word_reverse_def]
QED

Theorem mask_slice_low[local]:
  k ≤ dimindex(:α) ⇒
  (slice_mask (&dimindex(:α)) 0 (&k) : α word) = (1w << k) - 1w
Proof
  strip_tac >>
  simp[armv9_p1Theory.slice_mask_def, armv9_p1Theory.sail_ones_def,
       armv9_p1Theory.sail_mask_def] >>
  simp[sail2_operators_mwordsTheory.zeros_def,
       sail2_operators_mwordsTheory.not_vec_def, sail2_operators_mwordsTheory.shiftl_def,
       sail2_operators_mwordsTheory.sub_vec_def] >>
  simp_tac bool_ss [sail2_operatorsTheory.shiftl_mword_def,
       sail2_operators_mwordsTheory.vector_truncate_def, sail2_operators_mwordsTheory.zero_extend_def,
       sail2_valuesTheory.nat_of_int_def, integerTheory.int_ge,
       wordsTheory.WORD_NOT_0, wordsTheory.WORD_NEG_1,
       wordsTheory.SHIFT_ZERO, wordsTheory.w2w_def, wordsTheory.w2n_n2w] >>
  Cases_on `k = dimindex(:α)` >> gvs[] >>
  `(1w : α word) << dimindex(:α) = 0w` by
    (simp_tac bool_ss [GSYM wordsTheory.WORD_EQ] >> rpt strip_tac >>
     asm_simp_tac (bool_ss ++ fcpLib.FCP_ss)
       [wordsTheory.word_bit_def, wordsTheory.word_lsl_def, wordsTheory.word_0] >>
     decide_tac) >>
  asm_simp_tac bool_ss [wordsTheory.WORD_NEG_1, wordsTheory.WORD_ADD_0,
       wordsTheory.WORD_SUB_LZERO, wordsTheory.word_sub_def,
       sail2_valuesTheory.int_of_mword_def, lemTheory.w2ui_def,
       integerTheory.int_sub, GSYM integer_wordTheory.word_i2w_add,
       integer_wordTheory.i2w_w2n, integer_wordTheory.i2w_minus_1] >>
  simp[wordsTheory.word_1_n2w, integer_wordTheory.i2w_minus_1]
QED

Theorem crc_update_low[local]:
  k ≤ dimindex(:α) ⇒
  vector_update_subrange_from_subrange (&dimindex(:α)) (old : α word) (&k - 1) 0
    new (&k - 1) 0 =
  (new && ((1w << k) - 1w)) || (old && ¬((1w << k) - 1w))
Proof
  strip_tac >>
  `(&k : int) - 1 - 0 + 1 = &k` by intLib.ARITH_TAC >>
  simp[armv9_p1Theory.vector_update_subrange_from_subrange_def, wordsTheory.word_len_def,
       sail2_operators_mwordsTheory.shiftl_def, sail2_operators_mwordsTheory.shiftr_def,
       sail2_operatorsTheory.shiftl_mword_def, sail2_operatorsTheory.shiftr_mword_def,
       sail2_operators_mwordsTheory.extz_vec_def, sail2_operators_mwordsTheory.not_vec_def,
       sail2_operators_mwordsTheory.and_vec_def, sail2_operators_mwordsTheory.or_vec_def,
       sail2_valuesTheory.nat_of_int_def, wordsTheory.SHIFT_ZERO, mask_slice_low]
QED

Theorem crc_xor_low[local]:
  32 ≤ i ∧ i ≤ dimindex(:α) ⇒
  vector_update_subrange_from_subrange (&dimindex(:α)) (old : α word) (&i - 1) 0
    (old ?? (w2w (poly : word32) << (i - 32))) (&i - 1) 0 =
  old ?? (w2w poly << (i - 32))
Proof
  strip_tac >> asm_simp_tac bool_ss [crc_update_low, GSYM wordsTheory.WORD_EQ] >>
  rpt strip_tac >>
  `((1w << i) - 1w : α word) ' x ⇔ x < i` by
    asm_simp_tac bool_ss [wordsTheory.SHIFT_1_SUB_1] >>
  Cases_on `x < i` >>
  asm_simp_tac (bool_ss ++ fcpLib.FCP_ss)
    [wordsTheory.word_bit_def, wordsTheory.word_or_def, wordsTheory.word_and_def,
     wordsTheory.word_1comp_def, wordsTheory.SHIFT_1_SUB_1] >>
  `i - 32 ≤ x ∧ x - (i - 32) < dimindex(:α) ∧ 32 ≤ x - (i - 32)` by decide_tac >>
  `¬(x - (i - 32) < dimindex(:32))` by
    (simp_tac (bool_ss ++ wordsLib.SIZES_ss) [] >> decide_tac) >>
  asm_simp_tac (bool_ss ++ fcpLib.FCP_ss)
    [wordsTheory.word_xor_def, wordsTheory.word_lsl_def, wordsTheory.w2w]
QED

Theorem crc_reflected_step[local]:
  k + 32 < dimindex(:α) ⇒
  word_reverse (if word_bit (dimindex(:α) - 1 - k) (w : α word) then
      w ?? (w2w (poly : word32) << (dimindex(:α) - 1 - k - 32))
    else w) >>> SUC k =
  ((word_reverse w >>> k) >>> 1) ??
  (if word_bit 0 (word_reverse w >>> k) then w2w (word_reverse poly) else 0w)
Proof
  strip_tac >> simp_tac bool_ss [LET_THM] >>
  `k < dimindex(:α) ∧ dimindex(:α) - 1 - k ≤ dimindex(:α) - 1` by decide_tac >>
  `word_bit 0 (word_reverse (w : α word) >>> k) =
    word_bit (dimindex(:α) - 1 - k) w` by
    asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss)
      [wordsTheory.word_bit_def, wordsTheory.word_lsr_def, wordsTheory.word_reverse_def] >>
  `dimindex(:32) ≤ dimindex(:α)` by (simp[] >> decide_tac) >>
  `dimindex(:α) - 1 - k - 32 + SUC k = dimindex(:α) - dimindex(:32)` by
    (simp[] >> decide_tac) >>
  `dimword(:α) = dimword(:32) * 2 ** (dimindex(:α) - dimindex(:32))` by
    (`dimindex(:32) + (dimindex(:α) - dimindex(:32)) = dimindex(:α)` by decide_tac >>
     asm_simp_tac bool_ss [wordsTheory.dimword_def, GSYM EXP_ADD]) >>
  `(w2w (word_reverse (poly : word32)) : α word) <<
      (dimindex(:α) - dimindex(:32)) >>> (dimindex(:α) - dimindex(:32)) =
    w2w (word_reverse poly)` by
    (irule wordsTheory.lsl_lsr >>
     `w2n (w2w (word_reverse poly) : α word) * 2 ** (dimindex(:α) - dimindex(:32)) <
       dimword(:32) * 2 ** (dimindex(:α) - dimindex(:32))` by
       simp[wordsTheory.w2w_lt, arithmeticTheory.LT_MULT_RCANCEL] >>
     ASM_REWRITE_TAC[]) >>
  `k + 1 = SUC k` by decide_tac >>
  Cases_on `word_bit (dimindex(:α) - 1 - k) w` >>
  ASM_SIMP_TAC bool_ss [wordsTheory.word_reverse_thm, GSYM wordsTheory.LSR_BITWISE,
    wordsTheory.WORD_XOR_CLAUSES, wordsTheory.LSR_ADD, widen_reverse]
QED

Theorem crc_reflected_loop[local]:
  ∀k data.
  k + n ≤ dimindex(:α) - 32 ∧ 32 ≤ dimindex(:α) ⇒
  word_reverse
    (FOLDL (λw i. if word_bit i w then w ?? (w2w (poly : word32) << (i - 32)) else w)
      (data : α word) (GENLIST (λj. dimindex(:α) - 1 - (k + j)) n)) >>> (k + n) =
  FUNPOW (λv. (v >>> 1) ?? (if word_bit 0 v then w2w (word_reverse poly) else 0w))
    n (word_reverse data >>> k)
Proof
  Induct_on `n` >- simp[] >> rpt strip_tac >>
  `k + 32 < dimindex(:α) ∧ SUC k + n ≤ dimindex(:α) - 32` by decide_tac >>
  `k + SUC n = SUC k + n` by decide_tac >>
  simp_tac bool_ss [GENLIST_CONS, listTheory.FOLDL, arithmeticTheory.FUNPOW, combinTheory.o_DEF] >>
  `GENLIST (λj. dimindex(:α) - 1 - (k + SUC j)) n =
    GENLIST (λj. dimindex(:α) - 1 - (SUC k + j)) n` by
    simp[GENLIST_FUN_EQ, ADD1, AC ADD_ASSOC ADD_COMM] >>
  ASM_SIMP_TAC bool_ss [arithmeticTheory.ADD_0] >>
  first_x_assum (qspecl_then [`SUC k`, `if word_bit (dimindex(:α) - 1 - k) data then
    data ?? (w2w (poly : word32) << (dimindex(:α) - 1 - k - 32)) else data`] mp_tac) >>
  ASM_SIMP_TAC bool_ss [] >> disch_then SUBST1_TAC >>
  drule crc_reflected_step >>
  disch_then (qspecl_then [`data`, `poly`] (mp_tac o SIMP_RULE bool_ss [LET_THM])) >>
  disch_then (fn th => ASM_REWRITE_TAC[th])
QED

Theorem index_list_down[local]:
  ∀b. index_list (&(b + n) - 1) (&b) (-1) = GENLIST (λj. &(b + n - 1 - j)) n
Proof
  Induct_on `n` >> gen_tac >-
    (`¬(&b ≤ &b - 1 : int)` by intLib.ARITH_TAC >>
     ONCE_REWRITE_TAC[sail2_valuesAuxiliaryTheory.index_list_rw] >> simp[]) >>
  `&(b + SUC n) - 1 = &(b + n) : int` by
    (REWRITE_TAC[ADD1, GSYM integerTheory.INT_ADD] >> intLib.ARITH_TAC) >>
  `b + SUC n - 1 = b + n` by decide_tac >>
  ONCE_REWRITE_TAC[sail2_valuesAuxiliaryTheory.index_list_rw, GENLIST_CONS] >>
  simp[combinTheory.o_DEF, integerTheory.INT_LE] >>
  first_x_assum (qspec_then `b` mp_tac) >>
  simp[GENLIST_FUN_EQ, integerTheory.int_sub, ADD1]
QED

Theorem extract_word_concat:
  FINITE (UNIV:α set) ∧ dimindex(:β) = 2 * dimindex(:α) ∧ k < dimindex(:α) ⇒
  ((k + dimindex(:α) - 1 >< k) (((hi:α word) @@ (lo:α word)) : β word) : α word) =
    lo >>> k || hi << (dimindex(:α) - k)
Proof
  simp[GSYM wordsTheory.WORD_EQ, wordsTheory.word_bit_def] >>
  rpt strip_tac >>
  `k + x < 2 * dimindex(:α)` by decide_tac >>
  asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss ++ numSimps.ARITH_ss)
    [wordsTheory.word_extract_def, wordsTheory.word_bits_def,
     wordsTheory.word_concat_def, wordsTheory.word_join_def, fcpTheory.index_sum,
     wordsTheory.w2w, wordsTheory.word_lsl_def, wordsTheory.word_lsr_def,
     wordsTheory.word_or_def, wordsTheory.DIMINDEX_GT_0, LET_THM] >>
  Cases_on `x + k < dimindex(:α)` >>
  full_simp_tac (srw_ss() ++ fcpLib.FCP_ss ++ numSimps.ARITH_ss) [wordsTheory.w2w] >>
  AP_TERM_TAC >> decide_tac
QED

Theorem reverse_low32[local]:
  32 ≤ dimindex(:α) ⇒
  word_reverse (w2w (data : α word) : word32) =
  w2w (word_reverse data >>> (dimindex(:α) - 32))
Proof
  strip_tac >> simp_tac bool_ss [GSYM wordsTheory.WORD_EQ] >> rpt strip_tac >>
  `x < 32` by fs[] >>
  `x < dimindex(:α) ∧ x ≤ 31 ∧ 31 - x < 32 ∧ 31 - x < dimindex(:α) ∧
    x + (dimindex(:α) - 32) < dimindex(:α) ∧
    dimindex(:α) - 1 - (x + (dimindex(:α) - 32)) = 31 - x` by decide_tac >>
  asm_simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ fcpLib.FCP_ss ++ numSimps.REDUCE_ss)
    [wordsTheory.word_reverse_def, wordsTheory.word_bit_def, wordsTheory.w2w,
     wordsTheory.word_lsr_def]
QED

Theorem crc_subrange32[local]:
  32 ≤ dimindex(:α) ⇒ (subrange_vec_dec (w : α word) 31 0 : word32) = w2w w
Proof
  strip_tac >> simp_tac bool_ss [sail2_operators_mwordsTheory.subrange_vec_dec_def,
    EVAL ``nat_of_int 31``, EVAL ``nat_of_int 0``, GSYM wordsTheory.WORD_EQ] >>
  rpt strip_tac >>
  `x < 32 ∧ x < dimindex(:α)` by fs[] >>
  `x ≤ 31 ∧ x ≤ dimindex(:α) - 1` by decide_tac >>
  asm_simp_tac (bool_ss ++ wordsLib.SIZES_ss ++ fcpLib.FCP_ss ++ numSimps.ARITH_ss)
    [wordsTheory.word_bit_def, wordsTheory.word_extract_def, wordsTheory.word_bits_def,
     wordsTheory.w2w, combinTheory.o_DEF]
QED

Theorem crc_nat_of_int[local]:
  nat_of_int (&n) = n
Proof
  simp[sail2_valuesTheory.nat_of_int_def]
QED

Theorem poly32mod2_word[local]:
  32 ≤ dimindex(:α) ⇒
  word_reverse (Poly32Mod2 (data : α word) poly) =
  w2w (FUNPOW (λv. (v >>> 1) ?? (if word_bit 0 v then w2w (word_reverse poly) else 0w))
    (dimindex(:α) - 32) (word_reverse data))
Proof
  strip_tac >>
  `32 + (dimindex(:α) - 32) = dimindex(:α)` by decide_tac >>
  mp_tac (Q.INST [`n` |-> `dimindex(:α) - 32`] (Q.SPEC `32` index_list_down)) >>
  asm_simp_tac bool_ss [armv9_p25Theory.Poly32Mod2_def, LET_THM, wordsTheory.word_len_def,
    foreach_foldl, crc_subrange32, reverse_low32] >>
  disch_then SUBST1_TAC >>
  `GENLIST (λj. &(dimindex(:α) - 1 - j)) (dimindex(:α) - 32) =
    MAP (λj : num. &j : int) (GENLIST (λj. dimindex(:α) - 1 - j) (dimindex(:α) - 32))` by
    simp[listTheory.MAP_GENLIST, combinTheory.o_DEF] >>
  ASM_REWRITE_TAC[rich_listTheory.FOLDL_MAP] >>
  qmatch_goalsub_abbrev_tac `FOLDL body data indices` >>
  `FOLDL body data indices =
    FOLDL (λw i. if word_bit i w then w ?? (w2w (poly : word32) << (i - 32)) else w)
      data indices` by
    (irule listTheory.FOLDL_CONG >> simp[Abbr `indices`, listTheory.MEM_GENLIST] >>
     rpt strip_tac >> gvs[] >>
     qabbrev_tac `i = dimindex(:α) - (j + 1)` >>
     `32 ≤ i ∧ i < dimindex(:α) ∧ i ≤ dimindex(:α)` by (fs[Abbr `i`] >> decide_tac) >>
     `(&i - 32 : int) = &(i - 32)` by intLib.ARITH_TAC >>
     `dimindex(:α) - (j + 33) = i - 32` by (fs[Abbr `i`] >> decide_tac) >>
     asm_simp_tac bool_ss [Abbr `body`, vec_of_bits_at, crc_xor_low,
       armv9_p1Theory.ZeroExtend1_def, sail2_operators_mwordsTheory.zero_extend_def,
       sail2_operators_mwordsTheory.shiftl_def, sail2_operatorsTheory.shiftl_mword_def,
       sail2_operators_mwordsTheory.xor_vec_def, crc_nat_of_int]) >>
  ASM_REWRITE_TAC[] >> simp_tac bool_ss [Abbr `indices`] >>
  mp_tac (Q.SPECL [`0`, `data`] (Q.INST [`n` |-> `dimindex(:α) - 32`] crc_reflected_loop)) >>
  asm_simp_tac bool_ss [arithmeticTheory.ADD_CLAUSES, arithmeticTheory.LESS_EQ_REFL,
    wordsTheory.SHIFT_ZERO]
QED

Theorem reverse_concat_zero[local]:
  FINITE univ(:α) ∧ FINITE univ(:β) ∧ dimindex(:γ) = dimindex(:α) + dimindex(:β) ⇒
  word_reverse (concat_vec (v : α word) (0w : β word) : γ word) = w2w (word_reverse v)
Proof
  strip_tac >>
  `dimindex(:α + β) = dimindex(:γ)` by simp[fcpTheory.index_sum] >>
  `dimindex(:α) ≤ dimindex(:γ) ∧ dimindex(:α) ≤ dimindex(:α + β)` by decide_tac >>
  simp_tac bool_ss [sail2_operators_mwordsTheory.concat_vec_def, wordsTheory.word_concat_def,
    wordsTheory.word_join_def, LET_THM, wordsTheory.w2w_0, wordsTheory.WORD_OR_CLAUSES] >>
  `(w2w ((w2w v : (α + β) word) << dimindex(:β)) : γ word) =
    (w2w v : γ word) << dimindex(:β)` by
    (simp_tac bool_ss [GSYM wordsTheory.WORD_EQ] >> rpt strip_tac >>
     `x < dimindex(:α + β) ∧ x - dimindex(:β) < dimindex(:α + β) ∧
       x - dimindex(:β) < dimindex(:γ)` by decide_tac >>
     asm_simp_tac (bool_ss ++ fcpLib.FCP_ss)
       [wordsTheory.word_bit_def, wordsTheory.w2w, wordsTheory.word_lsl_def]) >>
  asm_simp_tac bool_ss [wordsTheory.word_reverse_thm, widen_reverse] >>
  `dimindex(:γ) - dimindex(:α) = dimindex(:β)` by decide_tac >>
  asm_simp_tac bool_ss [arithmeticTheory.ADD_SUB2] >>
  irule wordsTheory.lsl_lsr >>
  `dimword(:γ) = dimword(:α) * 2 ** dimindex(:β)` by
    asm_simp_tac bool_ss [wordsTheory.dimword_def, EXP_ADD] >>
  asm_simp_tac (bool_ss ++ numSimps.REDUCE_ss)
    [arithmeticTheory.LT_MULT_RCANCEL, arithmeticTheory.EXP_POS, wordsTheory.w2w_lt]
QED

Theorem crc_bit0_widen[local]:
  dimindex(:α) ≤ dimindex(:β) ⇒
  word_bit 0 (w2w (w : α word) : β word) = word_bit 0 w
Proof
  strip_tac >>
  `0 < dimindex(:α) ∧ 0 < dimindex(:β)` by simp[] >>
  asm_simp_tac bool_ss [wordsTheory.word_bit_def, wordsTheory.w2w,
    arithmeticTheory.ZERO_LESS_EQ]
QED

Theorem crc_bit0_xor[local]:
  word_bit 0 ((a : α word) ?? b) ⇔ word_bit 0 a ≠ word_bit 0 b
Proof
  simp_tac (srw_ss() ++ fcpLib.FCP_ss) [wordsTheory.word_bit_def, wordsTheory.word_xor_def]
QED

Theorem crc_widen_step[local]:
  32 ≤ dimindex(:α) ∧ dimindex(:β) ≤ dimindex(:α) ⇒
  ((w2w (crc : word32) ?? w2w (src : β word)) : α word) >>> 1 ??
  (if word_bit 0 (w2w crc ?? w2w src : α word) then w2w poly else 0w) =
  w2w (crc32_bit poly crc (word_bit 0 src)) ?? w2w (src >>> 1)
Proof
  strip_tac >>
  `dimindex(:32) ≤ dimindex(:α)` by fs[] >>
  simp_tac bool_ss [LET_THM, crc32_bit_def] >>
  asm_simp_tac bool_ss [GSYM wordsTheory.LSR_BITWISE, widen_lsr,
    GSYM wordsTheory.WORD_w2w_OVER_BITWISE] >>
  `word_bit 0 (w2w crc ?? w2w src : α word) ⇔ word_bit 0 crc ≠ word_bit 0 src` by
    asm_simp_tac bool_ss [crc_bit0_xor, crc_bit0_widen] >>
  Cases_on `word_bit 0 (crc : word32)` >> Cases_on `word_bit 0 (src : β word)` >>
  asm_simp_tac bool_ss [wordsTheory.w2w_0, wordsTheory.WORD_XOR_CLAUSES,
                       AC wordsTheory.WORD_XOR_ASSOC wordsTheory.WORD_XOR_COMM]
QED

Theorem crc_widen_loop[local]:
  ∀crc (src : β word).
  32 ≤ dimindex(:α) ∧ dimindex(:β) ≤ dimindex(:α) ∧ dimindex(:β) ≤ 64 ⇒
  FUNPOW (λ(v : α word). (v >>> 1) ?? (if word_bit 0 v then w2w poly else 0w))
    n (w2w crc ?? w2w src) =
  w2w (crc32_bits poly n crc (w2w src)) ?? w2w (src >>> n)
Proof
  Induct_on `n` >- simp[crc32_bits_def] >> rpt strip_tac >>
  `dimindex(:β) ≤ dimindex(:64)` by fs[] >>
  simp_tac bool_ss [arithmeticTheory.FUNPOW, combinTheory.o_DEF, crc32_bits_def] >>
  asm_simp_tac bool_ss [SIMP_RULE bool_ss [LET_THM] crc_widen_step,
    crc_bit0_widen, GSYM widen_lsr] >>
  first_x_assum (qspecl_then [`crc32_bit poly crc (word_bit 0 src)`, `src >>> 1`] mp_tac) >>
  asm_simp_tac bool_ss [wordsTheory.LSR_ADD, ADD1, AC ADD_ASSOC ADD_COMM]
QED

Theorem crc_word_result[local]:
  FINITE univ(:β) ∧ dimindex(:γ) = 32 + dimindex(:β) ∧ dimindex(:β) ≤ 64 ⇒
  word_reverse (Poly32Mod2
    (xor_vec (concat_vec (word_reverse (acc : word32)) (0w : β word))
             (concat_vec (word_reverse (src : β word)) (0w : word32)) : γ word) poly) =
  crc32_bits (word_reverse poly) (dimindex(:β)) acc (w2w src)
Proof
  strip_tac >>
  `32 ≤ dimindex(:γ) ∧ dimindex(:β) ≤ dimindex(:γ) ∧
    dimindex(:γ) - 32 = dimindex(:β) ∧
    dimindex(:γ) = dimindex(:β) + dimindex(:32) ∧
    dimindex(:γ) = dimindex(:32) + dimindex(:β)` by (fs[] >> decide_tac) >>
  `FINITE univ(:32)` by simp[] >>
  `word_reverse (concat_vec (word_reverse src) (0w : word32) : γ word) =
    w2w (word_reverse (word_reverse (src : β word)))` by
    (irule reverse_concat_zero >> ASM_REWRITE_TAC[] >> decide_tac) >>
  `word_reverse (concat_vec (word_reverse acc) (0w : β word) : γ word) =
    w2w (word_reverse (word_reverse (acc : word32)))` by
    (irule reverse_concat_zero >> ASM_REWRITE_TAC[] >> decide_tac) >>
  asm_simp_tac bool_ss [poly32mod2_word, sail2_operators_mwordsTheory.xor_vec_def,
    wordsTheory.word_reverse_thm] >>
  asm_simp_tac bool_ss [crc_widen_loop, wordsTheory.LSR_LIMIT, LESS_EQ_REFL,
    wordsTheory.w2w_0, wordsTheory.WORD_XOR_CLAUSES, wordsTheory.w2w_w2w] >>
  simp[wordsTheory.WORD_ALL_BITS, wordsTheory.w2w_id]
QED

Theorem crc_bit_lsr1[local]:
  word_bit i ((w : word64) >>> 1) ⇔ word_bit (i + 1) w
Proof
  `i ≤ 63 ⇔ i < 64` by decide_tac >>
  `i + 1 ≤ 63 ⇔ i + 1 < 64` by decide_tac >>
  Cases_on `i < 64` >>
  asm_simp_tac (bool_ss ++ fcpLib.FCP_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss)
    [wordsTheory.word_bit_def, wordsTheory.word_lsr_def] >>
  decide_tac
QED

Theorem crc32_bits_low[local]:
  ∀acc src other.
    (∀i. i < n ⇒ word_bit i src = word_bit i other) ⇒
    crc32_bits poly n acc src = crc32_bits poly n acc other
Proof
  Induct_on `n` >- simp[crc32_bits_def] >> rpt strip_tac >>
  `word_bit 0 src = word_bit 0 other` by simp[] >>
  simp_tac bool_ss [crc32_bits_def] >> ASM_REWRITE_TAC[] >>
  first_x_assum irule >> rpt strip_tac >>
  simp_tac bool_ss [crc_bit_lsr1] >> first_x_assum irule >> decide_tac
QED

Theorem crc32_bits_cast:
  n ≤ dimindex(:β) ⇒
  crc32_bits poly n acc (w2w (w2w (src : word64) : β word)) =
  crc32_bits poly n acc src
Proof
  strip_tac >> irule crc32_bits_low >> rpt strip_tac >>
  `i < dimindex(:β) ∧ (i ≤ 63 ⇔ i < 64)` by decide_tac >>
  Cases_on `i < 64` >> asm_simp_tac (srw_ss() ++ fcpLib.FCP_ss)
    [wordsTheory.word_bit_def, wordsTheory.w2w]
QED

Theorem crc_reflected_polynomials[local]:
  word_reverse (0x04c11db7w : word32) = 0xedb88320w ∧
  word_reverse (0x1edc6f41w : word32) = 0x82f63b78w
Proof
  simp[wordsTheory.word_reverse_n2w] >> EVAL_TAC
QED

Theorem crc_encoded_polynomials[local]:
  (integer_subrange 79764919 31 0 : word32) = 0x04c11db7w ∧
  (integer_subrange 517762881 31 0 : word32) = 0x1edc6f41w
Proof
  simp[integer_subrange_as_word] >> EVAL_TAC
QED

Theorem execute_crc_word:
  (execute_aarch64_instrs_integer_crc c d m n 8 =
    bindS (X_read n 32) (λacc. bindS (X_read m 8) (λsrc : word8.
      X_set d 32 (crc32_bits (if c then 0x82f63b78w else 0xedb88320w) 8 acc (w2w src))))) ∧
  (execute_aarch64_instrs_integer_crc c d m n 16 =
    bindS (X_read n 32) (λacc. bindS (X_read m 16) (λsrc : word16.
      X_set d 32 (crc32_bits (if c then 0x82f63b78w else 0xedb88320w) 16 acc (w2w src))))) ∧
  (execute_aarch64_instrs_integer_crc c d m n 32 =
    bindS (X_read n 32) (λacc. bindS (X_read m 32) (λsrc : word32.
      X_set d 32 (crc32_bits (if c then 0x82f63b78w else 0xedb88320w) 32 acc (w2w src))))) ∧
  (execute_aarch64_instrs_integer_crc c d m n 64 =
    bindS (X_read n 32) (λacc. bindS (X_read m 64) (λsrc : word64.
      X_set d 32 (crc32_bits (if c then 0x82f63b78w else 0xedb88320w) 64 acc (w2w src)))))
Proof
  Cases_on `c` >>
  simp_tac bool_ss [LET_THM, armv9_p25Theory.execute_aarch64_instrs_integer_crc_def,
    sail2_concurrency_interfaceTheory.bind_def] >>
  simp[bind_return_fail, crc_encoded_polynomials, bit_reverse_word] >>
  simp[crc_word_result, crc_reflected_polynomials]
QED
