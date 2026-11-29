(* Evaluation of instructions that access memory: the specification's loads
   and stores are not evaluated but rewritten with the closed forms of
   aslMemLemmasTheory, as arm64-hol reads and writes memory. *)
structure aslMemLib =
struct

open HolKernel boolLib bossLib
open arm64AslTheory aslMemLemmasTheory

fun ERR f m = mk_HOL_ERR "aslMemLib" f m

(* The evaluator's definitions without the loads and stores, and with
   integer_subrange of a register number, a register number modulo 32 and
   prefetches in closed form. *)
val mem_cmp =
  List.foldl (fn (c, cmp) => computeLib.scrub_const cmp c)
    (computeLib.copy aslEvalLib.exec_cmp)
    [``Mem_read``, ``Mem_set``, ``Mem_read__1``, ``Mem_set__1``, ``Prefetch``]
  |> computeLib.add_thms [integer_subrange_w2n_5, Prefetch_returnS, int_mod_w2n_5,
                          int_mod_w2n_5_add, fmod_int_w2n_5, fmod_int_w2n_5_add]

(* The stateful simpset, built here once rather than within the first
   proof step that uses it. *)
val mem_ss = srw_ss ()

(* The closed forms by function and size: single transfers, and pair
   transfers (Mem_read__1 and Mem_set__1 with ispair T). *)
val closed_forms =
  [(``Mem_read``, [(1, Mem_read_1), (2, Mem_read_2), (4, Mem_read_4), (8, Mem_read_8),
                   (16, Mem_read_16)]),
   (``Mem_set``, [(1, Mem_set_1), (2, Mem_set_2), (4, Mem_set_4), (8, Mem_set_8),
                  (16, Mem_set_16)]),
   (``Mem_read__1``, [(8, Mem_read_pair_8), (16, Mem_read_pair_16)]),
   (``Mem_set__1``, [(8, Mem_set_pair_8), (16, Mem_set_pair_16)])]
val arity = [(``Mem_read``, 4), (``Mem_set``, 5), (``Mem_read__1``, 5), (``Mem_set__1``, 6)]

(* A load or store of a state the goal fixes: Mem_read a n acc st,
   Mem_set a n acc v st or their pair forms, with no bound variable in it. *)
fun mem_redex fvs t =
  let
    fun is_redex t =
      let val (f, args) = strip_comb t
      in List.exists (fn (c, k) => same_const f c andalso length args = k) arity andalso
         List.all (fn v => tmem v fvs) (free_vars t)
      end
      handle HOL_ERR _ => false
  in
    find_term is_redex t
  end

(* The arm64-hol state whose memory the specification's state st holds:
   that of state_rel's assumption on st, or the one a store wrote. *)
fun mem_state asms st =
  let
    val m = rhs (concl (QCONV (SIMP_CONV mem_ss []) ``(^st).memstate``))
    val st0 = rand m handle HOL_ERR _ => m
    fun rel a =
      case strip_comb a of
        (c, [s, st']) => if same_const c ``state_rel`` andalso aconv st' st0
                         then SOME s else NONE
      | _ => NONE
  in
    if can (match_term ``asl_mem (x:arm64_state).mem``) m then rand (rand m)
    else
      case List.mapPartial rel asms of
        s :: _ => s
      | [] => raise ERR "mem_state" ("no state_rel for " ^ term_to_string st)
  end

(* The instance of a closed form for a redex, its conditions proved from the
   assumptions. *)
fun mem_instance asms t =
  let
    val (f, args) = strip_comb t
    val is_read = same_const f ``Mem_read`` orelse same_const f ``Mem_read__1``
    val n = intSyntax.int_of_term (el 2 args) |> Arbint.toInt
    val forms = snd (Lib.first (fn (c, _) => same_const f c) closed_forms)
    val lemma = case assoc1 n forms of
                  SOME (_, th) => th
                | NONE => raise ERR "mem_instance" ("size " ^ Int.toString n)
    val st = last args
    val s = mem_state asms st
    val sv = Lib.first (fn v => fst (dest_var v) = "s") (free_vars (concl lemma))
    val (si, sty) = match_term sv s
    val lemma = INST si (INST_TYPE sty lemma)
    val (hyps, body) = dest_imp (concl lemma)
    val eqn = if is_read then body else snd (dest_exists body)
    val (tmi, tyi) = match_term (lhs eqn) t
    val lemma = INST tmi (INST_TYPE tyi lemma)
    (* The conditions hold of the states the instruction started from. *)
    val rel_asms = List.filter (fn a => can (match_term ``state_rel s asl``) a orelse
                                        can (match_term ``arm64_asl_ok asl``) a) asms
    (* With the facts evaluation uses, in the form it states registers in
       (the exception level of a descriptor not yet evaluated, say). *)
    val rel_facts = List.concat (map (fst o aslEvalLib.assum_facts o ASSUME) rel_asms)
    val hyps_th =
      TAC_PROOF ((rel_asms, fst (dest_imp (concl lemma))),
        FULL_SIMP_TAC mem_ss
          ([plain_acc_def, arm64_asl_ok_memstate, arm64_asl_ok_tagstate] @
           aslEvalLib.rel_simps @ rel_facts))
    val th = MP lemma hyps_th
    (* The address as arm64-hol's access check states it, when the
       specification computes it otherwise (an extended register offset
       masked, say), so that both read and write the same bytes. *)
    val addr = hd args
    fun isa_addr a =
      case strip_comb a of
        (c, [_, _, _, _, x]) => if same_const c ``access_ok`` then SOME x else NONE
      | _ => NONE
    (* The specification reads registers where arm64-hol has s.regs and
       s.sp: the assumptions relating them, those excluding register 31,
       and state_rel's equations. *)
    val reg_asms = map ASSUME (List.filter (fn a => is_forall a orelse is_neg a) asms) @
                   List.concat (map (snd o aslEvalLib.assum_facts o ASSUME) rel_asms)
    fun addr_eq x =
      if aconv x addr then NONE
      else
        let val th1 = QCONV (SIMP_CONV mem_ss (integer_wordTheory.i2w_pos :: reg_asms)) addr
        in SOME (TRANS th1 (blastLib.BBLAST_PROVE (mk_eq (rhs (concl th1), x)))) end
        handle HOL_ERR _ => NONE | HolSatLib.SAT_cex _ => NONE
    val rw_rhs = if is_read then RAND_CONV else QUANT_CONV o RAND_CONV
  in
    case List.mapPartial addr_eq (List.mapPartial isa_addr asms) of
      eq :: _ => CONV_RULE (rw_rhs (PURE_ONCE_REWRITE_CONV [eq])) th
    | [] => th
  end

(* The arm64-hol state a store's closed form wrote, write_bytes ... s,
   abbreviated by a fresh variable: evaluation then carries a variable
   rather than every store's bytes. *)
fun abbrev_store eq : tactic = fn (asms, g) =>
  let
    fun is_write t = case strip_comb t of
                       (c, args) => same_const c ``write_bytes`` andalso length args = 5
    val w = find_term is_write (rhs (concl eq))
    val v = variant (free_varsl (g :: asms)) (mk_var ("sw", type_of w))
  in
    Q.ABBREV_TAC [ANTIQUOTE (mk_eq (v, w))] (asms, g)
  end

(* One step of the evaluation of the term select picks from the goal: a load
   or store rewritten, or else a slice of evaluation. With abbrev, a store
   leaves its state abbreviated (abbrev_store). *)
fun mem_step_tac abbrev select : tactic = fn (asms, g) =>
  let
    val t = select g
  in
    case total (mem_redex (free_varsl (g :: asms))) t of
      SOME r =>
        let val th = mem_instance asms r
        in
          (* A store's tags are a fresh variable; its equation is not
             kept, as each holds the states of the stores before it. *)
          if is_exists (concl th) then
            CHOOSE_THEN (fn eq => PURE_ONCE_REWRITE_TAC [eq] THEN
                                  (if abbrev then abbrev_store eq else ALL_TAC)) th
              (asms, g)
          else PURE_ONCE_REWRITE_TAC [th] (asms, g)
        end
    | NONE =>
      let
        val old = !aslEvalLib.exec_compset
        val () = aslEvalLib.exec_compset := mem_cmp
        val r = aslEvalLib.exec_step_tac select (asms, g)
                handle e => (aslEvalLib.exec_compset := old; raise e)
      in
        aslEvalLib.exec_compset := old; r
      end
  end

(* The bounds of the reads of 4 and 8 bytes in the goal, as assumptions
   of it, for bit-blasting with the reads as unknown words. *)
val READ_BOUNDS_TAC : tactic = fn (asms, g) =>
  let
    fun bound t =
      case strip_comb t of
        (c, [_, k, _, _]) =>
          if not (same_const c ``read_bytes``) then NONE
          else
            let
              val th = case total numSyntax.int_of_term k of
                         SOME 1 => SOME read_bytes_1_bound
                       | SOME 2 => SOME read_bytes_2_bound
                       | SOME 4 => SOME read_bytes_4_bound
                       | SOME 8 => SOME read_bytes_8_bound
                       | _ => NONE
            in
              Option.map (fn th =>
                let val pat = rand (rator (lhs (concl th)))
                    val (tmi, tyi) = match_term pat t
                in INST tmi (INST_TYPE tyi th) end) th
            end
      | _ => NONE
    val reads = HOLset.listItems (HOLset.addList (empty_tmset,
                  find_terms (fn t => isSome (bound t)) g))
  in
    MAP_EVERY (mp_tac o valOf o bound) reads (asms, g)
  end

(* Rewrites with vreg_write_low where its mask is a literal. *)
val VREG_WRITE_CONV : conv = fn t =>
  let val th = PART_MATCH (lhs o rand) vreg_write_low t
  in MP th (EQT_ELIM (EVAL (fst (dest_imp (concl th))))) end

(* A memory's byte updates (a =+ b) in order of their addresses' offsets
   from a common base, highest outermost: so that a store's bytes as the
   specification writes them and as arm64-hol does, in another order (the
   registers of a multiple-structure store, say), are the same updates.
   Updates at different bases keep their order. *)
local
  fun offset a =
    case total wordsSyntax.dest_word_add a of
      SOME (p, c) =>
        (case total wordsSyntax.dest_n2w c of
           SOME (n, _) => (p, numSyntax.dest_numeral n)
         | NONE => (a, Arbnum.zero))
    | NONE => (a, Arbnum.zero)
  val neq_conv =
    QCONV (SIMP_CONV (srw_ss())
             [wordsTheory.WORD_EQ_ADD_LCANCEL, wordsTheory.WORD_ADD_INV_0_EQ])
  (* WORD_ADD_INV_0_EQ takes the sum on the left: base = base + c the
     other way round. *)
  fun raw_neq a b = EQF_ELIM (neq_conv (mk_eq (a, b)))
                    handle HOL_ERR _ => GSYM (EQF_ELIM (neq_conv (mk_eq (b, a))))
  (* a ≠ b at the same base, proved once for each pair of offsets with the
     base a variable: a sort compares the same offsets many times. *)
  val neq_cache = ref (Redblackmap.mkDict Term.compare)
  fun neq a b =
    let
      val (p, _) = offset a
      val v = mk_var ("sort_base", type_of p)
      val key = mk_eq (subst [p |-> v] a, subst [p |-> v] b)
      val th =
        case Redblackmap.peek (!neq_cache, key) of
          SOME th => th
        | NONE =>
          let val th = raw_neq (lhs key) (rhs key)
          in neq_cache := Redblackmap.insert (!neq_cache, key, th); th end
    in
      INST [v |-> p] th
    end
  fun INSERT_CONV t =
    let
      val ((a, _), m) = combinSyntax.dest_update_comb t
      val ((b, _), _) = combinSyntax.dest_update_comb m
      val (p, i) = offset a
      val (q, j) = offset b
    in
      if not (aconv p q) orelse Arbnum.> (i, j) then raise UNCHANGED
      else if aconv a b then REWR_CONV combinTheory.UPDATE_EQ t
      else (REWR_CONV (MATCH_MP combinTheory.UPDATE_COMMUTES (neq a b)) THENC
            RAND_CONV INSERT_CONV) t
    end
    handle HOL_ERR _ => raise UNCHANGED
in
  fun SORT_BYTES_CONV t =
    if combinSyntax.is_update_comb t
    then (RAND_CONV SORT_BYTES_CONV THENC INSERT_CONV) t
    else raise UNCHANGED
end

(* arm64-hol's multiple-structure store unrolled into its stores of
   elements, by evaluation rather than rewriting: its counts are numerals.
   Each register is read from the state before the stores (stores leave
   the vector registers alone), or the term grows with every register. *)
val STORE_VECTORS_CONV =
  computeLib.CBV_CONV
    (computeLib.add_thms [numLib.SUC_RULE arm64IsaTheory.store_vectors_def,
                          numLib.SUC_RULE arm64IsaTheory.scatter_def,
                          aslLemmasTheory.write_bytes_fields]
       (computeLib.copy reduceLib.num_compset))

(* Both sides of an equation of memories, sorted. *)
val SORT_BYTES_TAC = CONV_TAC (BINOP_CONV SORT_BYTES_CONV)

(* In a goal ∃asl'. t = {(Value (), asl')} ∧ ..., t. *)
val MEM_STEP_TAC = mem_step_tac false (lhs o fst o dest_conj o snd o dest_exists)

(* MEM_STEP_TAC for instructions of many stores (the multiple-structure
   stores, say), each store's state abbreviated; unabbrev_all_tac gives the
   states back once evaluation is over. *)
val MEM_ABBREV_STEP_TAC = mem_step_tac true (lhs o fst o dest_conj o snd o dest_exists)

end
