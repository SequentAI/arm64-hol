(* Symbolic evaluation of the Armv9.4-A specification (asl-equiv/model).

   CEVAL evaluates with every definition of the Sail and Lem libraries and of
   the model's types theory, plus the instruction-set entry points, so an
   instruction's decode runs down to the call of its execute function. Adapted
   from HOL's examples/l3-machine-code/arm8/asl-equiv/l3_equivalenceLib. *)
structure aslEvalLib =
struct

open HolKernel boolLib bossLib
open armv9_p32Theory arm64AslTheory aslLemmasTheory

fun pilot_simulation th =
  LIST_CONJ (map (CONJUNCT1 o REWRITE_RULE [asl_sim_both_def])
                 (CONJUNCTS (SPEC_ALL th)))

(* After the evaluation of an instruction: the definitions relating the two
   states, and arm64-hol's for the instruction's effect. *)
val rel_simps = [
  state_rel_def, arm64_asl_ok_def, arm64_asl_full_def, arm64_asl_config_def,
  gpr_rel_def, vreg_rel_def, flag_rel_def,
  armv9_typesTheory.PC_ref_def, armv9_typesTheory.SP_EL0_ref_def,
  armv9_typesTheory.FPCR_ref_def, armv9_typesTheory.FPSR_ref_def,
  armv9_typesTheory.PSTATE_ref_def, armv9_typesTheory.Z_ref_def,
  armv9_typesTheory.FeatureImpl_ref_def, armv9_typesTheory.SCTLR_EL1_ref_def,
  armv9_typesTheory.HCR_EL2_ref_def,
  armv9_typesTheory.CPACR_EL1_ref_def, armv9_typesTheory.CPTR_EL2_ref_def, armv9_typesTheory.CPTR_EL3_ref_def,
  armv9_typesTheory.TCR_EL1_ref_def, armv9_typesTheory.EDSCR_ref_def,
  armv9_typesTheory.SCR_EL3_ref_def, armv9_typesTheory.MPAM3_EL3_ref_def,
  armv9_typesTheory.MPAM2_EL2_ref_def, armv9_typesTheory.SPESampleInFlight_ref_def,
  armv9_typesTheory.max_implemented_smeveclen_ref_def, armv9_typesTheory.ZCR_EL3_ref_def,
  arm64IsaTheory.set_gpr_def, arm64IsaTheory.set_base_def,
  arm64IsaTheory.base_reg_def, arm64IsaTheory.advance_def,
  arm64IsaTheory.functional_storage_def, combinTheory.APPLY_UPDATE_THM,
  word5_eq_n2w, wordsTheory.EXTRACT_ALL_BITS, low_word32, flags_word_bits, write_bytes_fp_fields]

(* Word equalities left by evaluation recur many times per instruction, so
   their bit-blasting results, failures included, are remembered. *)
val eq_trace = ref false
val eq_memo = ref (Redblackmap.mkDict Term.compare : (term, thm option) Redblackmap.dict)
fun memo_eq_conv t =
  let val r = case Redblackmap.peek (!eq_memo, t) of
                SOME r => r
              | NONE =>
                  (* Bit-blasting cannot settle integer arithmetic, and can
                     search for long trying. *)
                  if can (find_term (fn x => type_of x = intSyntax.int_ty)) t then NONE else
                  let val () = if !eq_trace then print ("BLAST " ^ term_to_string t ^ "\n") else ()
                      (* Only decisions: an undecided equation's bit-level
                         form (carry chains, say) is much bigger. *)
                      fun decision th =
                        let val r = rhs (concl th)
                        in if aconv r T orelse aconv r F then SOME th else NONE end
                      val t0 = Time.now ()
                      val r = decision (blastLib.BBLAST_CONV t)
                              handle UNCHANGED => NONE | HOL_ERR _ => NONE
                      val () = if !eq_trace then print ("BLAST done " ^ (if isSome r then "rewrote" else "no") ^ " " ^ Time.toString (Time.- (Time.now (), t0)) ^ "\n") else ()
                  in eq_memo := Redblackmap.insert (!eq_memo, t, r); r end
  in case r of SOME th => th | NONE => raise UNCHANGED end
local
  val tyvars = [alpha, beta, gamma, delta, etyvar, ftyvar]
  fun add_type (ty, cmp) =
    computeLib.add_datatype_info cmp (Option.valOf (TypeBase.fetch ty))
    handle _ => cmp
  fun add_types thy cmp =
    List.foldl add_type cmp
      (map (fn (name, arity) =>
              mk_thy_type {Args = List.take (tyvars, arity), Thy = thy, Tyop = name})
           (types thy))
  fun unpack (DefnBase.STDEQNS t) = t
    | unpack (DefnBase.OTHER t) = t
  (* Equations used in place of definitions: word-level arithmetic
     (aslLemmas), and recursion equations in place of the WFREC forms. A
     compset rule refers to the entries of the constants on its right-hand
     side as they are when it is added, so the definitions these replace are
     never added, rather than removed afterwards. *)
  val overrides = [
    aslLemmasTheory.AddWithCarry_add_with_carry, aslLemmasTheory.ConditionHolds_word,
    aslLemmasTheory.execute_test_branch_word, aslLemmasTheory.execute_move_wide_word,
    aslLemmasTheory.integer_subrange_as_word,
    aslLemmasTheory.execute_divide_quot, aslLemmasTheory.execute_mul_high_word,
    aslLemmasTheory.ror_nonnegative, aslLemmasTheory.execute_logical_shifted_word,
    aslLemmasTheory.count_leading_zero_bits_word, aslLemmasTheory.count_leading_sign_bits_word,
    aslLemmasTheory.bit_count_word, aslLemmasTheory.bit_reverse_word, aslLemmasTheory.execute_rbit_word,
    aslLemmasTheory.execute_add_extend64_word, aslLemmasTheory.execute_add_extend32_word,
    armv9_p25Theory.execute_aarch64_instrs_integer_arithmetic_add_sub_extendedreg_def,
    aslLemmasTheory.decode_bit_masks64_word, aslLemmasTheory.decode_bit_masks32_word,
    armv9_p25Theory.DecodeBitMasks_def,
    aslLemmasTheory.execute_logical_immediate64_word, aslLemmasTheory.execute_logical_immediate32_word,
    armv9_p25Theory.execute_aarch64_instrs_integer_logical_immediate_def,
    aslLemmasTheory.execute_bitfield_sign32,
    armv9_p25Theory.execute_aarch64_instrs_integer_bitfield_def,
    armv9_p25Theory.execute_aarch64_instrs_integer_crc_def,
    SIMP_RULE bool_ss [LET_THM] aslLemmasTheory.execute_crc_word,
    aslLemmasTheory.read_gpr_eq, aslLemmasTheory.write_gpr_eq,
    aslLemmasTheory.n2w_w2n_add, aslLemmasTheory.bool_of_bitU_eq,
    aslLemmasTheory.add_vec_word, aslLemmasTheory.add_vec_int_word,
    aslLemmasTheory.foreachM_rw, sail2_valuesAuxiliaryTheory.index_list_rw,
    sail2_valuesAuxiliaryTheory.bools_of_nat_aux_rw, aslLemmasTheory.whileM_unfold]
  fun head th =
    th |> CONJUNCTS |> hd |> SPEC_ALL |> concl |> lhs |> strip_comb |> fst
  val overridden = map head overrides
  fun overrides_def th =
    List.exists (same_const (head th)) overridden handle HOL_ERR _ => false
  fun add_def (th, cmp) =
    if overrides_def th then cmp
    else computeLib.add_thms [th] cmp handle HOL_ERR _ => cmp
  (* Register writes are added as function updates (update_lambda), which
     evaluation reduces without going under a binder; alignment on words as
     shifts (align_bits_word), since evaluation unfolds the dictionary
     argument before an equation for align_bits could match it. *)
  val def_rewrites =
    [arm64AslTheory.update_lambda, aslLemmasTheory.align_bits_word]
  fun add_defs thy cmp =
    List.foldl add_def cmp
      (map (PURE_REWRITE_RULE def_rewrites o unpack o #thm)
           (DefnBase.thy_userdefs {thyname = thy}))
  val thys = [
    "lem_machine_word", "lem", "sail2_instr_kinds", "sail2_operators_bitlists",
    "sail2_operators_mwords", "sail2_operators", "sail2_stateAuxiliary",
    "sail2_state_monad", "sail2_state", "sail2_string",
    "sail2_valuesAuxiliary", "sail2_values", "sail2_concurrency_interface",
    "sail2_monadic_combinators", "sail2_undefined_concurrency_interface",
    "prelude", "undefined_override", "armv9_types"]
  fun def_of name =
    case Term.decls name of
      c :: _ => DB.fetch (#Thy (dest_thy_const c)) (name ^ "_def")
    | [] => raise mk_HOL_ERR "aslEvalLib" "def_of" ("no constant " ^ name)
  (* The instruction-set entry point and decode, down to the call of each
     instruction's own decode function. *)
  val entry_defs = map def_of [
    "ExecuteA64", "DecodeA64", "DecodeA64_BranchExcSys",
    "DecodeA64_DataProcFPSIMD", "DecodeA64_DataProcImm", "DecodeA64_DataProcReg",
    "DecodeA64_LoadStore", "DecodeA64_Reserved", "DecodeA64_SME",
    "DecodeA64_SVE", "DecodeA64_Unallocated1", "DecodeA64_Unallocated2"]
in
  val cmp =
    computeLib.copy reduceLib.num_compset
    |> pairLib.add_pair_compset
    |> optionLib.OPTION_rws
    |> combinLib.add_combin_compset
    |> wordsLib.add_words_compset true
    |> computeLib.add_thms [wordsTheory.WORD_AND_CLAUSES, wordsTheory.WORD_OR_CLAUSES,
                            wordsTheory.WORD_XOR_CLAUSES]
    (* add_with_carry stays as it is: AddWithCarry_add_with_carry states the
       specification's AddWithCarry with it, as arm64-hol does. *)
    |> (fn c => computeLib.scrub_const c wordsSyntax.add_with_carry_tm)
    (* Keep CSSC CNT in the shared word-level form, avoiding a sum of
       individual register bits in the symbolic result. *)
    |> (fn c => computeLib.scrub_const c wordsSyntax.bit_count_tm)
    |> intReduce.add_int_compset
    |> computeLib.add_conv
         (bitstringSyntax.v2w_tm, 1, bitstringLib.v2w_n2w_CONV)
    |> computeLib.add_conv
         (``$= : α word -> α word -> bool``, 2, memo_eq_conv)
    |> bitstringLib.add_bitstring_compset
    |> stringLib.add_string_compset
    |> (fn cmp => List.foldl (fn (thy, c) => add_types thy c) cmp thys)
    |> (fn cmp => List.foldl (fn (thy, c) => add_defs thy c) cmp thys)
    (* Register names stay as num_to_dec_string, as in gpr_rel. *)
    |> (fn c => computeLib.scrub_const c ``num_to_dec_string``)
    |> computeLib.add_thms
         (map (PURE_REWRITE_RULE [arm64AslTheory.update_lambda]) overrides)
    (* The instruction fetched, as arm64-hol's fetch, which evaluation
       leaves as it is: decode then waits for its encoding. *)
    |> computeLib.add_thms [aslLemmasTheory.FLOOKUP_asl_mem, sumTheory.sum_case_def,
                            aslLemmasTheory.fetch_bits, wordsTheory.w2w_id]
    |> computeLib.add_thms (arm64AslTheory.arm64_asl_next_def :: entry_defs)
    |> computeLib.add_thms [pred_setTheory.IMAGE_INSERT, pred_setTheory.IMAGE_EMPTY,
         pred_setTheory.BIGUNION_INSERT, pred_setTheory.BIGUNION_EMPTY,
         pred_setTheory.UNION_EMPTY, pred_setTheory.INSERT_UNION_EQ]
  val CEVAL = computeLib.CBV_CONV cmp
  (* A field of an instruction's encoding, (h >< l) w, as the variable of
     the encoding that it is, or as the constant it is when the encoding
     fixes its bits (Rt of PRFM with t = 31, say), proved bit by bit.
     Encodings are built from fields with w2w, shifts by constants, ors
     and ands; which bit of w is which is read off its structure first,
     so that only fields are proved and other extracts fail at once.
     Fields recur, so each is proved once. *)
  fun ERR f m = mk_HOL_ERR "aslEvalLib" f m
  val trace = ref false
  datatype bit = C of bool | V of term * int | U
  fun width t = Arbnum.toInt (wordsSyntax.size_of t)
  (* The bits of an encoding, least significant first. *)
  fun bits t =
    if is_var t then List.tabulate (width t, fn i => V (t, i))
    else if wordsSyntax.is_word_literal t then
      let val n = wordsSyntax.dest_word_literal t
      in List.tabulate (width t, fn i =>
           C (Arbnum.mod (Arbnum.div (n, Arbnum.pow (Arbnum.two, Arbnum.fromInt i)),
                          Arbnum.two) = Arbnum.one))
      end
    else if wordsSyntax.is_w2w t then
      let val src = bits (fst (wordsSyntax.dest_w2w t))
      in List.tabulate (width t, fn i => if i < length src then List.nth (src, i) else C false)
      end
    else if wordsSyntax.is_word_lsl t then
      let val (w, n) = wordsSyntax.dest_word_lsl t
          val k = numSyntax.int_of_term n
          val src = bits w
      in List.tabulate (width t, fn i => if i < k then C false else List.nth (src, i - k))
      end
    else if wordsSyntax.is_word_or t orelse wordsSyntax.is_word_and t then
      let val is_or = wordsSyntax.is_word_or t
          val (x, y) = if is_or then wordsSyntax.dest_word_or t else wordsSyntax.dest_word_and t
          fun f (C a, C b) = C (if is_or then a orelse b else a andalso b)
            | f (C a, b) = if a = is_or then C a else b
            | f (a, C b) = if b = is_or then C b else a
            | f _ = U
      in ListPair.map f (bits x, bits y) end
    else List.tabulate (width t, fn _ => U)
  val field_cache = ref ([] : thm list)
  fun field_conv t =
    case List.find (fn th => aconv (lhs (concl th)) t) (!field_cache) of
      SOME th => th
    | NONE =>
    let
      val (h, l, w, _) = wordsSyntax.dest_word_extract t
      val _ = not (wordsSyntax.is_word_literal w) orelse
              raise ERR "FIELD_CONV" "a literal"
      val (h, l) = (numSyntax.int_of_term h, numSyntax.int_of_term l)
      val bs = List.drop (bits w, l)
      val bs = List.tabulate (width t, fn i =>
                 if i <= h - l andalso i < length bs then List.nth (bs, i) else C false)
      fun is_c (C _) = true | is_c _ = false
      val rhs_tm =
        if List.all is_c bs then
          wordsSyntax.mk_n2w
            (numSyntax.mk_numeral
               (List.foldr (fn (C b, n) => Arbnum.+ (Arbnum.* (n, Arbnum.two),
                                                      if b then Arbnum.one else Arbnum.zero)
                             | (_, n) => n) Arbnum.zero bs),
             wordsSyntax.dim_of t)
        else
          case hd bs of
            V (v, 0) =>
              if type_of v = type_of t andalso
                 List.all (fn (i, b) => case b of V (v', j) => aconv v v' andalso i = j
                                                | _ => false)
                   (ListPair.zip (List.tabulate (length bs, I), bs))
              then v else raise ERR "FIELD_CONV" "not a field"
          | _ => raise ERR "FIELD_CONV" "not a field"
      val th = blastLib.BBLAST_PROVE (mk_eq (t, rhs_tm))
    in
      field_cache := th :: List.take (!field_cache, Int.min (length (!field_cache), 63));
      th
    end
  fun FIELD_CONV t =
    (if !trace then
       let val t0 = Time.now ()
           val r = (SOME (field_conv t) handle e => (NONE))
           val d = Time.toReal (Time.- (Time.now (), t0))
       in
         if d > 0.02 then print ("FIELD " ^ Real.toString d ^ " " ^
                                 (case r of SOME _ => "ok " | NONE => "fail ") ^
                                 term_to_string t ^ "\n") else ();
         ()
       end
     else ();
     field_conv t)
    handle HolSatLib.SAT_cex _ => raise ERR "FIELD_CONV" "not a field"
         | Subscript => raise ERR "FIELD_CONV" "not a field"
         | Empty => raise ERR "FIELD_CONV" "not a field"
  val FIELDS_CONV = DEPTH_CONV FIELD_CONV

  (* Every definition of the specification, for evaluating execution on a
     given state. Weak reduction (none under binders) keeps the branches
     not taken unevaluated. So loops unfold one iteration at a time, only
     once their condition is true or false: while (as WHILE) and whileM
     (as its first iteration, whileM_unfold). *)
  val model_thys =
    ["prelude", "undefined_override", "armv9_types"] @
    List.tabulate (32, fn i => "armv9_p" ^ Int.toString (i + 1))
  val exec_cmp =
    List.foldl (fn (thy, c) => add_defs thy c) (computeLib.copy cmp)
      (List.filter (fn t => t <> "armv9_types") model_thys)
    |> (fn c => computeLib.set_skip c boolSyntax.conditional (SOME 1))
    |> computeLib.add_thms [WhileTheory.WHILE]
    (* Fields of the encoding as what they are, so that evaluation goes
       on with the field (a register number, say) rather than its bits. *)
    |> computeLib.add_conv (wordsSyntax.word_extract_tm, 3, FIELD_CONV)
  (* A variant of exec_cmp: extend applied to the base compset, then the
     model's definitions but those of the constants cs. A rule refers to
     the entries of the constants on its right-hand side as they are when
     it is added, so a definition left out must never be added (rather than
     scrubbed afterwards), and rules in place of one go in before the
     definitions whose right-hand sides call it. *)
  fun exec_cmp_with cs extend =
    let
      fun keep th = not (List.exists (same_const (head th)) cs) handle HOL_ERR _ => true
      fun add_defs_but thy cmp =
        List.foldl add_def cmp
          (List.filter keep
             (map (PURE_REWRITE_RULE def_rewrites o unpack o #thm)
                (DefnBase.thy_userdefs {thyname = thy})))
    in
      List.foldl (fn (thy, c) => add_defs_but thy c) (extend (computeLib.copy cmp))
        (List.filter (fn t => t <> "armv9_types") model_thys)
      |> (fn c => computeLib.set_skip c boolSyntax.conditional (SOME 1))
      |> computeLib.add_thms [WhileTheory.WHILE]
      |> computeLib.add_conv (wordsSyntax.word_extract_tm, 3, FIELD_CONV)
    end
  (* The compset evaluation uses: exec_cmp, or a variant of it a theory
     sets (one leaving some definitions out, say). *)
  val exec_compset = ref exec_cmp
  fun EXEC t = computeLib.WEAK_CBV_CONV (!exec_compset) t

  (* Evaluates a definition about the specification's state with every
     definition of the specification, splitting it into its conjuncts. *)
  fun facts_of defs th =
    th |> CONV_RULE (computeLib.CBV_CONV
                       (computeLib.add_thms (wordsTheory.word_bit_def :: defs) exec_cmp))
       |> CONJUNCTS


  (* Fixed fields stay constant even when an overlapping word is symbolic. *)
  fun LITERAL_FIELD_CONV t =
    let
      val (hi, lo, w, _) = wordsSyntax.dest_word_extract t
      val _ = if type_of w = ``:word32`` andalso
                 numSyntax.is_numeral hi andalso numSyntax.is_numeral lo
              then () else raise UNCHANGED
      fun zero v = v |-> wordsSyntax.mk_n2w (numSyntax.zero_tm, wordsSyntax.dest_word_type (type_of v))
      val w' = rhs (concl (EVAL (subst (map zero (free_vars t)) t)))
      val _ = if wordsSyntax.is_word_literal w' then () else raise UNCHANGED
    in
      blastLib.BBLAST_PROVE (mk_eq (t, w'))
      handle HolSatLib.SAT_cex _ => raise UNCHANGED
    end

  val LITERAL_FIELDS_CONV = DEPTH_CONV LITERAL_FIELD_CONV

  (* Proves a guard true or false from facts about bits of registers. Integer
     comparisons of words' values become comparisons of words first. *)
  val guard_conv =
    QCONV (SIMP_CONV (srw_ss())
      [integerTheory.int_ge, integerTheory.int_gt, integerTheory.INT_LT,
       integerTheory.INT_LE, integerTheory.INT_INJ, aslLemmasTheory.w2n_le_word_ls,
       aslLemmasTheory.w2n_lt_31, aslLemmasTheory.w2n_lt_64, aslLemmasTheory.w2n_add_lt_64,
       aslLemmasTheory.w2n_lt_word_lo, aslLemmasTheory.word_lo_w2n,
       aslLemmasTheory.int_sub_lt_0, aslLemmasTheory.w2n_eq_n2w,
       integer_wordTheory.i2w_pos])
  (* A bit of a word no fact mentions (of a stored register or a byte of
     memory, say) cannot be decided; bit-blasting would only search. *)
  fun free_bit facts t =
    fcpSyntax.is_fcp_index t andalso
    let val w = fst (fcpSyntax.dest_fcp_index t)
    in not (wordsSyntax.is_word_literal w) andalso
       not (List.exists (fn th => can (find_term (aconv w)) (concl th)) facts)
    end
  (* Integer guards (on vector lengths, minima of register fields, say) by
     linear arithmetic, given the bounds of the words' values. *)
  val int_rws = [integerTheory.INT_MIN, lemTheory.w2ui_def,
                 sail2_valuesTheory.align_int_def]
  (* An integer that is a choice among words (the minimum of register
     fields, say). *)
  fun is_nat_choice t =
    (intSyntax.is_injected t andalso wordsSyntax.is_w2n (rand t)) orelse
    (is_cond t andalso
     let val (_, x, y) = dest_cond t in is_nat_choice x andalso is_nat_choice y end)
  fun nat_choices t =
    if is_cond t andalso type_of t = intSyntax.int_ty andalso is_nat_choice t then [t]
    else if is_comb t then nat_choices (rator t) @ nat_choices (rand t)
    else []
  (* Decides an integer guard with the bounds of the words in it. A choice
     among words is only known not to be negative: deciding with that
     alone saves the decision procedure a case split per choice. *)
  fun prove_int t =
    if not (can (find_term (fn x => type_of x = intSyntax.int_ty)) t) then NONE else
    let
      val th = QCONV (PURE_REWRITE_CONV int_rws) t
      val cs = HOLset.listItems (HOLset.addList (empty_tmset, nat_choices (rhs (concl th))))
      val vs = map (fn _ => genvar intSyntax.int_ty) cs
      val goal = subst (ListPair.map (op |->) (cs, vs)) (rhs (concl th))
      val ws = HOLset.listItems (HOLset.addList (empty_tmset, find_terms wordsSyntax.is_w2n goal))
      val bounds = map (fn w => CONV_RULE (RAND_CONV EVAL)
                                  (ISPEC (wordsSyntax.dest_w2n w) wordsTheory.w2n_lt)) ws
      val nonneg = map (fn v => intSyntax.mk_leq (intSyntax.zero_tm, v)) vs
      val hyps = map concl bounds @ nonneg
      val proved =
        if null hyps then intLib.COOPER_PROVE goal
        else
          let
            val imp = intLib.COOPER_PROVE (mk_imp (list_mk_conj hyps, goal))
                      |> INST (ListPair.map (op |->) (vs, cs))
            val nonneg_ths = map (fn c => intLib.COOPER_PROVE
                                            (intSyntax.mk_leq (intSyntax.zero_tm, c))) cs
          in MP imp (LIST_CONJ (bounds @ nonneg_ths)) end
    in SOME (EQ_MP (SYM th) proved) end
    handle HOL_ERR _ => NONE | UNCHANGED => NONE
  (* The terms bit-blasting treats as unknowns: words and booleans that are
     not built by the word, bit and logical operations it reasons about. *)
  local
    val operator_thys = ["bool", "min", "words", "fcp", "arithmetic", "num", "numeral",
                         "bit", "pair", "integer_word", "integer", "sum_num"]
    fun is_unknown x =
      (wordsSyntax.is_word_type (type_of x) orelse type_of x = bool) andalso
      not (null (free_vars x)) andalso
      (is_var x orelse
       let val h = fst (strip_comb x)
       in is_const h andalso not (mem (#Thy (dest_thy_const h)) operator_thys) end)
    fun unknowns t = HOLset.addList (empty_tmset, find_terms is_unknown t)
  in
    (* The facts sharing an unknown with t, or with such a fact, and so on. *)
    fun connected_facts facts t =
      let
        fun grow (known, chosen, rest) =
          let val (new, rest') =
                List.partition (fn (_, us) => not (HOLset.isEmpty (HOLset.intersection (us, known)))) rest
          in
            if null new then rev chosen
            else grow (List.foldl (fn ((_, us), k) => HOLset.union (us, k)) known new,
                       List.revAppend (map fst new, chosen), rest')
          end
      in grow (unknowns t, [], map (fn th => (th, unknowns (concl th))) facts) end
  end

  fun decide facts g =
    let
      (* Facts fix registers or their bits to values (the feature register,
         say); rewriting with them and evaluating can settle a guard by
         itself. *)
      fun rewrite_of th =
        if is_eq (concl th) then th
        else if is_neg (concl th) then EQF_INTRO th
        else EQT_INTRO th
      val eqs = map rewrite_of facts
      fun is_word_fact th =
        not (is_forall (concl th)) andalso
        (not (is_eq (concl th)) orelse
         wordsSyntax.is_word_type (type_of (lhs (concl th))))
      val word_facts = List.filter is_word_fact facts
      fun is_bool_lit t = aconv t T orelse aconv t F
      val free_bit = free_bit facts
      (* Fields of the encoding first, so that a guard on one (Rn = 31, say)
         is the fact about it (n ≠ 31w) that rewriting settles. *)
      val pre =
        if free_bit g then raise mk_HOL_ERR "aslEvalLib" "decide" "free bit" else
        QCONV (FIELDS_CONV THENC PURE_REWRITE_CONV eqs THENC EXEC THENC
               (fn t => if is_bool_lit t then raise UNCHANGED
                        else (guard_conv THENC REWRITE_CONV eqs) t)) g
      val g' = rhs (concl pre)
      (* Most guards hold or fail by themselves (bits of an instruction's
         encoding, say); only the rest need the facts. *)
      fun prove_alone t = SOME (blastLib.BBLAST_PROVE t)
                          handle HOL_ERR _ => NONE | UNCHANGED => NONE
                               | HolSatLib.SAT_cex _ => NONE
      (* Only the facts connected to the guard through the words and bits
         they constrain (a register read, say), directly or through other
         such facts: bit-blasting the rest costs time and cannot help. *)
      fun prove t =
        let
          val fs = connected_facts word_facts t
        in
          if null fs then NONE
          else SOME (MP (blastLib.BBLAST_PROVE (mk_imp (list_mk_conj (map concl fs), t)))
                        (LIST_CONJ fs))
        end
        handle HOL_ERR _ => NONE | UNCHANGED => NONE
             | HolSatLib.SAT_cex _ => NONE
      fun first [] = NONE
        | first (f :: fs) = case f () of NONE => first fs | r => r
    in
      if aconv g' T orelse aconv g' F then SOME pre
      else if free_bit g' then NONE
      else
        first [
          fn () => Option.map (fn th => TRANS pre (EQT_INTRO th)) (prove_int g'),
          fn () => Option.map (fn th => TRANS pre (EQF_INTRO th)) (prove_int (mk_neg g')),
          fn () => Option.map (fn th => TRANS pre (EQT_INTRO th)) (prove_alone g'),
          fn () => Option.map (fn th => TRANS pre (EQF_INTRO th)) (prove_alone (mk_neg g')),
          fn () => Option.map (fn th => TRANS pre (EQT_INTRO th)) (prove g'),
          fn () => Option.map (fn th => TRANS pre (EQF_INTRO th)) (prove (mk_neg g'))]
    end
    handle HOL_ERR _ => NONE

  (* Guards decided, and those found undecidable, from given facts, kept
     across evaluations (each step of a proof, and each case of a proof
     split into cases, evaluates on with mostly the same facts): by
     facts ⇒ guard, for the facts about the guard's variables, the only
     ones deciding it uses. *)
  val decided_memo = ref (Redblackmap.mkDict Term.compare : (term, thm) Redblackmap.dict)
  val undecided_memo = ref (HOLset.empty Term.compare)
  (* How many guards a round of evaluation tries to decide that have not
     been tried before: a fixed amount of work, as each can take a
     bit-blast. *)
  val guards_per_round = ref 4
  (* How many such guards a slice of evaluation tries in all: with a
     bit-blast each, most of a slice's work. *)
  val guards_per_slice = ref 2
  (* Evaluates an execution of the specification on a state, deciding the
     conditionals it gets stuck on from the facts, and, where none can be
     decided, rewriting with the equations rws (the state's memory and PC
     as arm64-hol's, say) and evaluating on: for at most the given number
     of rounds, or until stuck. Each round is a fixed amount of work, so
     that a proof replays the same on every machine. *)
  fun exec_with rounds facts rws tm =
    let
      val t0 = Time.now ()
      fun stamp () = Real.fmt (StringCvt.FIX (SOME 3)) (Time.toReal (Time.- (Time.now (), t0)))
      val globals = free_varsl (tm :: map concl (facts @ rws))
      fun closed g = List.all (fn v => tmem v globals) (free_vars g)
      (* The guards evaluation is stuck on: those of conditionals outside
         any binder (the code under a binder has not been reached yet),
         but for bits nothing can decide (those of a loaded byte) and T and
         F, which need no decision and would use up a round's. *)
      fun guards t =
        if is_cond t then
          let val (g, _, _) = dest_cond t
              val wanted = closed g andalso not (aconv g T orelse aconv g F) andalso
                           not (free_bit facts g)
          in (if wanted then [g] else []) @ guards g end
        else if is_comb t then guards (rator t) @ guards (rand t)
        else []
      val fact_vars = map (fn th => (concl th, free_vars (concl th))) facts
      (* The facts a decision of g can use: those sharing a variable with g,
         and those connected to it as decide's bit-blasting finds them. *)
      val keys = ref (Redblackmap.mkDict Term.compare)
      fun key g =
        case Redblackmap.peek (!keys, g) of
          SOME k => k
        | NONE =>
          let val vs = free_vars g
              val connected = map concl (connected_facts facts g)
              val fs = List.filter (fn (c, fvs) => null fvs orelse List.exists (fn v => tmem v vs) fvs
                                                   orelse tmem c connected)
                         fact_vars
              val k = mk_imp (list_mk_conj (map fst fs) handle HOL_ERR _ => T, g)
          in keys := Redblackmap.insert (!keys, g, k); k end
      (* A decision made under other assumptions with the same facts
         holds here only if it rests on assumptions made here too. *)
      val asms = List.foldl (fn (th, s) => HOLset.addList (s, hyp th)) empty_tmset facts
      fun memo_decision k =
        case Redblackmap.peek (!decided_memo, k) of
          SOME d => if HOLset.isSubset (hypset d, asms) then SOME d else NONE
        | NONE => NONE
      fun tried g = HOLset.member (!undecided_memo, key g)
      val left = ref (case rounds of NONE => valOf Int.maxInt | SOME _ => !guards_per_slice)
      fun decide_new g =
        (* A literal guard is no decision; rewriting with F = F, say, would
           not terminate. *)
        if aconv g T orelse aconv g F then NONE else
        let val k = key g in
          case memo_decision k of
            SOME d => SOME d
          | NONE =>
            (left := !left - 1;
             if !trace then print (stamp () ^ " EXEC deciding " ^ term_to_string g ^ "\n") else ();
             case decide facts g of
               NONE => (undecided_memo := HOLset.add (!undecided_memo, k);
                        if !trace then print (stamp () ^ " EXEC undecided " ^ term_to_string g ^ "\n")
                        else ();
                        NONE)
             | SOME d => (decided_memo := Redblackmap.insert (!decided_memo, k, d); SOME d))
        end
      (* The decisions of up to guards_per_round untried guards, and whether
         untried guards remain. *)
      fun decide_some gs =
        let
          fun go 0 gs ds = (ds, List.exists (not o tried) gs)
            | go _ [] ds = (ds, false)
            | go k (g :: gs) ds =
                if tried g then go k gs ds
                else case memo_decision (key g) of
                       SOME d => go k gs (d :: ds)
                     | NONE =>
                       case decide_new g of
                         NONE => go (k - 1) gs ds
                       | SOME d => go (k - 1) gs (d :: ds)
        in
          go (Int.min (!guards_per_round, !left)) gs []
        end
      fun out_of_rounds n = case rounds of NONE => false | SOME r => n >= r
      fun loop n th =
        if out_of_rounds n then th else
        case total (CONV_RULE (RAND_CONV (QCHANGED_CONV (PURE_REWRITE_CONV rws)))) th of
          SOME th' =>
            (if !trace then
               print (stamp () ^ " EXEC rewriting; size " ^
                      Int.toString (term_size (rhs (concl th))) ^ "\n")
             else ();
             loop (n + 1) (CONV_RULE (RAND_CONV (QCONV EXEC)) th'))
        | NONE =>
        (* The guards evaluation is stuck on that can be decided, a few at
           a time: each round evaluates the whole term again. *)
        case decide_some (HOLset.listItems (HOLset.addList (HOLset.empty Term.compare,
                                                            guards (rhs (concl th))))) of
          ([], more) => if more andalso !left > 0 then loop (n + 1) th else th
        | (ds, _) =>
            (if !trace then
               List.app (fn d => print (stamp () ^ " EXEC decided " ^ term_to_string (lhs (concl d)) ^
                                        " = " ^ term_to_string (rhs (concl d)) ^ "\n")) ds
             else ();
             case total (CONV_RULE (RAND_CONV (QCONV (PURE_REWRITE_CONV ds THENC EXEC)))) th of
               SOME th' => if aconv (rhs (concl th')) (rhs (concl th)) then th else loop (n + 1) th'
             | NONE => th)
    in
      loop 0 (QCONV EXEC tm)
    end
  fun EXEC_WITH_RW facts rws tm = exec_with NONE facts rws tm
  fun EXEC_WITH facts tm = EXEC_WITH_RW facts [] tm

  (* Facts from assumptions: the ASL configurations and state_rel split into the
     conditions they state, evaluated as the specification's registers are;
     other assumptions as they are. *)
  val ok_facts =
    facts_of [arm64AslTheory.arm64_asl_ok_def, arm64AslTheory.arm64_asl_config_def,
              aslLemmasTheory.asl_features_eq]
  val config_facts = facts_of [arm64_asl_config_def]
  val full_facts = facts_of [arm64_asl_full_def, arm64_asl_config_def, asl_features_v94_eq]
  (* Equations evaluated on each side, so that word equations stay
     equations. *)
  fun rel_facts th =
    th |> PURE_REWRITE_RULE [arm64AslTheory.state_rel_def, arm64AslTheory.vreg_rel_def,
                             arm64AslTheory.flag_rel_def, LET_THM]
       |> BETA_RULE
       |> CONJUNCTS
       |> map (fn c => if is_eq (concl c) then CONV_RULE (BINOP_CONV (QCONV EXEC)) c else c)
  fun is_app c th = same_const (fst (strip_comb (concl th))) c
                    handle HOL_ERR _ => false
  (* The facts of an assumption are the same at every step of a proof. *)
  val facts_memo = ref (Redblackmap.mkDict Term.compare)
  fun assum_facts th =
    case Redblackmap.peek (!facts_memo, concl th) of
      SOME r => r
    | NONE =>
      let val r =
            (* An abbreviation (of a state a store wrote, say) settles no
               guard. *)
            if is_app ``Abbrev`` th then ([], [])
            else if is_app ``arm64_asl_ok`` th then (ok_facts th, [])
            else if is_app ``arm64_asl_config`` th then (config_facts th, [])
            else if is_app ``arm64_asl_full`` th then (full_facts th, [])
            else if is_app ``state_rel`` th then
              let val fs = rel_facts th in (fs, List.filter (is_eq o concl) fs) end
            else ([th], if is_eq (concl th) then [th] else [])
      in facts_memo := Redblackmap.insert (!facts_memo, concl th, r); r end
  (* The configuration's facts, which every proof uses, computed once here
     rather than within a proof step. *)
  val _ = assum_facts (ASSUME ``arm64_asl_ok (asl:regstate sequential_state)``)
  (* Evaluates the first subterm of the goal matching pat, with the
     assumptions as facts and rewrites, and the extra rewrites rws. *)
  fun EXEC_AT_TAC pat rws : tactic = fn (asms, g) =>
    let
      val t = find_term (can (match_term pat)) g
      val (fs, eqs) = (List.concat ## List.concat)
                        (ListPair.unzip (map (assum_facts o ASSUME) asms))
      val th = EXEC_WITH_RW fs (eqs @ rws) t
    in
      PURE_ONCE_REWRITE_TAC [th] (asms, g)
    end
  (* One slice of evaluation of a subterm of the goal: rounds_per_step
     rounds of it, so that each proof step stays well within the tactic
     timeout; a proof gives as many such steps as the evaluation takes.
     Once the term is a single outcome with no conditional left in it
     to decide (one in the value read, say), a slice does nothing. *)
  val rounds_per_step = ref 4
  fun is_value_singleton t =
    pred_setSyntax.is_insert t andalso pred_setSyntax.is_empty (rand t) andalso
    can (match_term ``Value v``) (fst (pairSyntax.dest_pair (rand (rator t)))) andalso
    not (can (find_term is_cond) t)
    handle HOL_ERR _ => false
  fun exec_step_tac select : tactic = fn (asms, g) =>
    let
      val t = select g
    in
      if is_value_singleton t then ALL_TAC (asms, g)
      else
        let
          val t1 = Time.now ()
          val (fs, eqs) = (List.concat ## List.concat)
                            (ListPair.unzip (map (assum_facts o ASSUME) asms))
          val t2 = Time.now ()
          val th = exec_with (SOME (!rounds_per_step)) fs eqs t
          val () = if !trace then
                     print ("STEP facts " ^ Time.toString (Time.- (t2, t1)) ^
                            " exec " ^ Time.toString (Time.- (Time.now (), t2)) ^ "\n")
                   else ()
        in
          if aconv (rhs (concl th)) t then ALL_TAC (asms, g)
          else PURE_ONCE_REWRITE_TAC [th] (asms, g)
        end
    end
  (* In a goal ∃asl'. t = {(Value (), asl')} ∧ ..., t. *)
  val EXEC_STEP_TAC = exec_step_tac (lhs o fst o dest_conj o snd o dest_exists)
  val EXEC_LHS_STEP_TAC = exec_step_tac lhs
  (* Evaluates the left-hand side of the goal. *)
  val EXEC_TAC : tactic = fn (asms, g) =>
    EXEC_AT_TAC (lhs g) [] (asms, g)
  (* One slice of evaluation of the right-hand side of the goal. *)
  val EXEC_RHS_STEP_TAC = exec_step_tac rhs
end

end
