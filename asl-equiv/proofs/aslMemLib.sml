(* Evaluation of instructions that access memory: the specification's loads
   and stores are not evaluated but rewritten with the closed forms of
   aslMemLemmasTheory, as arm64-hol reads and writes memory. *)
structure aslMemLib =
struct

open HolKernel boolLib bossLib
open arm64AslTheory aslMemLemmasTheory

fun ERR f m = mk_HOL_ERR "aslMemLib" f m

(* Terms and types the tactics below test subterms against, parsed once:
   a quotation inside a test is parsed again at every subterm. *)
val vregs_ty = ``:2048 word list``
val vreg_ty = ``:2048 word``
val LUPDATE_tm = ``LUPDATE``
val read_bytes_tm = ``read_bytes``
val write_bytes_tm = ``write_bytes``

(* A write of vector register t + a over one of register t + b with a < b
   (t alone: a = 0), swapped: writes in order of their registers, so that a
   register's writes meet and merge (LUPDATE_LUPDATE_same), rather than the
   list keep every value each register held. *)
local
  fun reg i =
    let val x = wordsSyntax.dest_w2n (snd (numSyntax.dest_minus i))
    in
      case total wordsSyntax.dest_word_add x of
        SOME (p, c) => (p, numSyntax.dest_numeral (fst (wordsSyntax.dest_n2w c)))
      | NONE => (x, Arbnum.zero)
    end
  val neq_conv =
    SIMP_CONV (srw_ss()) [wordsTheory.WORD_EQ_ADD_LCANCEL, word_add_eq_self]
in
  fun LUPDATE_VREG_CONV t =
    let
      val (_, [_, i, m]) = strip_comb t
      val (c, [_, j, _]) = strip_comb m
      val _ = same_const c LUPDATE_tm orelse raise UNCHANGED
      val (p, a) = reg i
      val (q, b) = reg j
      val _ = aconv p q andalso Arbnum.< (a, b) orelse raise UNCHANGED
      val x = wordsSyntax.dest_w2n (snd (numSyntax.dest_minus i))
      val y = wordsSyntax.dest_w2n (snd (numSyntax.dest_minus j))
    in
      REWR_CONV (MATCH_MP LUPDATE_vreg_commute (EQF_ELIM (neq_conv (mk_eq (x, y))))) t
    end
    handle HOL_ERR _ => raise UNCHANGED | Bind => raise UNCHANGED
end

val fmod_int_tm = fst (strip_comb (lhs (concl fmod_int_w2n_5)))

(* fmod_int on integer literals, by its definition: the evaluator keeps
   fmod_int otherwise, until its arguments take a closed form's shape
   (fmod_int_w2n_5_add, say), rather than unfold it at a variable. *)
fun FMOD_INT_LIT_CONV t =
  let val (_, [a, b]) = strip_comb t
  in
    if intSyntax.is_int_literal a andalso intSyntax.is_int_literal b
    then (REWR_CONV armv9_p1Theory.fmod_int_def THENC
          computeLib.CBV_CONV aslEvalLib.exec_cmp) t
    else raise UNCHANGED
  end
  handle HOL_ERR _ => raise UNCHANGED | Bind => raise UNCHANGED

(* replicate_bits at a count that is a literal, unrolled into the OR of
   the element shifted (replicate_bits_suc), each shift a numeral. *)
val replicate_bits_tm = fst (strip_comb (lhs (concl replicate_bits_zero)))

fun REPLICATE_BITS_CONV t =
  let
    val (_, [_, c]) = strip_comb t
    val n = numSyntax.dest_numeral (intSyntax.dest_injected c)
  in
    if n = Arbnum.zero then REWR_CONV replicate_bits_zero t
    else (RAND_CONV (RAND_CONV numLib.num_CONV) THENC
          REWR_CONV replicate_bits_suc THENC
          LAND_CONV (RAND_CONV EVAL) THENC
          RAND_CONV REPLICATE_BITS_CONV) t
  end
  handle HOL_ERR _ => raise UNCHANGED | Bind => raise UNCHANGED

(* A vector register's value at 64 or 128 bits, extracted from the 2048 bits
   of the register file entry it was written as. *)
val extract_w2w_vreg =
  map (fn n =>
         let val th = extract_w2w_same
                      |> INST_TYPE [alpha |-> fcpSyntax.mk_int_numeric_type n,
                                    beta |-> fcpSyntax.mk_int_numeric_type 2048]
                      |> INST [``k:num`` |-> numSyntax.term_of_int (n - 1)]
         in MP th (EQT_ELIM (EVAL (fst (dest_imp (concl th))))) end)
      [64, 128]

(* The evaluator's definitions without the loads and stores, and with
   integer_subrange of a register number, a register number modulo 32,
   prefetches, vector register indices, and a read of a vector register
   after a write (its length, repeated writes and reads of the one
   written) in closed form. *)
val mem_cmp =
  aslEvalLib.exec_cmp_with
    [``Mem_read``, ``Mem_set``, ``Mem_read__1``, ``Mem_set__1``, ``Prefetch``, fmod_int_tm]
    (fn c => computeLib.scrub_const c replicate_bits_tm
      |> computeLib.add_conv (replicate_bits_tm, 2, REPLICATE_BITS_CONV)
      |> computeLib.add_thms
           ([integer_subrange_w2n_5, Prefetch_returnS, int_mod_w2n_5, int_mod_w2n_5_add,
             int_mod_w2n_5_unfolded, fmod_int_w2n_5, fmod_int_w2n_5_add,
             fmod_int_w2n_5_unfolded, fmod_int_w2n_5_add_unfolded,
             listTheory.LENGTH_LUPDATE, LUPDATE_LUPDATE_same, EL_LUPDATE_same,
             EL_LUPDATE_vreg, word_add_n2w_assoc, vreg_index_lt, vreg_index_nonneg,
             aslLemmasTheory.Num_ABS_31_w2n, combinTheory.I_THM,
             integer_wordTheory.i2w_pos] @ extract_w2w_vreg)
      |> computeLib.add_conv (``LUPDATE``, 3, LUPDATE_VREG_CONV)
      |> computeLib.add_conv (fmod_int_tm, 2, FMOD_INT_LIT_CONV))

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
                                        can (match_term ``arm64_asl_ok asl``) a orelse
                                        can (match_term ``arm64_asl_full asl``) a) asms
    (* With the facts evaluation uses, in the form it states registers in
       (the exception level of a descriptor not yet evaluated, say). *)
    val rel_facts = List.concat (map (fst o aslEvalLib.assum_facts o ASSUME) rel_asms)
    (* The conditions hold whatever a load has written to the vector
       registers, which a structure load does many times over: proved with
       those written as variables, simplifying no writes. The registers as
       the state held them stay, for the facts about them. *)
    val conds = fst (dest_imp (concl lemma))
    fun written x = type_of x = vregs_ty andalso can (find_term (same_const LUPDATE_tm)) x
    val zs = HOLset.listItems (HOLset.addList (empty_tmset, find_terms written conds))
    val gens = map (fn z => z |-> genvar (type_of z)) zs
    val hyps_th =
      TAC_PROOF ((rel_asms, subst gens conds),
        FULL_SIMP_TAC mem_ss
          ([plain_acc_def, arm64_asl_ok_memstate, arm64_asl_ok_tagstate,
            arm64_asl_full_memstate, arm64_asl_full_tagstate] @
           aslEvalLib.rel_simps @ rel_facts))
      |> INST (map (fn {redex, residue} => residue |-> redex) gens)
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
                       (c, args) => same_const c write_bytes_tm andalso length args = 5
    val w = find_term is_write (rhs (concl eq))
    val v = variant (free_varsl (g :: asms)) (mk_var ("sw", type_of w))
  in
    Q.ABBREV_TAC [ANTIQUOTE (mk_eq (v, w))] (asms, g)
  end

(* The values a structure load writes to vector registers, each element
   inserted into the register's value before (word_modify ... v),
   abbreviated by fresh variables once evaluation has them: the goal
   holds each in several places, and each holds the one before. *)
(* Each subterm of the goal is_target picks (given the goal) abbreviated,
   as name, name', ... *)
fun abbrev_terms name is_target (asms, g) =
  case find_terms (is_target (asms, g)) g of
    [] => ALL_TAC (asms, g)
  | w :: _ =>
      let val v = variant (free_varsl (g :: asms)) (mk_var (name, type_of w))
      in (Q.ABBREV_TAC [ANTIQUOTE (mk_eq (v, w))] THEN abbrev_terms name is_target) (asms, g) end

fun abbrev_vreg_values (asms, g) =
  let
    val fvs = free_varsl (g :: asms)
    (* A value still being evaluated has a conditional outside binders,
       whose guard evaluation has yet to decide; under an abbreviation it
       never would. *)
    fun open_cond t =
      is_cond t orelse
      (is_comb t andalso (open_cond (rator t) orelse open_cond (rand t)))
    (* A register's value, holding an element loaded, not the whole
       2048-bit register the specification merges it into: a read of its
       low bits collapses to the value only with the merge in sight. *)
    fun is_value t =
      wordsSyntax.is_word_modify t andalso not (open_cond t) andalso
      type_of t <> vreg_ty andalso
      can (find_term (same_const read_bytes_tm)) t andalso
      List.all (fn v => tmem v fvs) (free_vars t)
  in
    abbrev_terms "vr" (K is_value) (asms, g)
  end

(* The 2048-bit registers a finished load wrote, abbreviated for the close:
   the specification's merges hold 2048-bit masks that the simplifier
   would otherwise work through at every step. *)
val abbrev_merges =
  abbrev_terms "vz" (fn _ => fn t =>
    wordsSyntax.is_word_modify t andalso type_of t = vreg_ty)

(* The 2048-bit masks of the specification's vector register writes, each
   a numeral of 2048 bits, abbreviated as evaluation meets them: a load's
   goal holds one per register written, many times over, and a read back
   takes only bits that the write's value sets, not the mask's. *)
val abbrev_masks =
  abbrev_terms "vm" (fn _ => fn t =>
    wordsSyntax.is_n2w t andalso numSyntax.is_numeral (rand t) andalso type_of t = vreg_ty)

(* A structure load's reads and writes of the vector registers it loads,
   collapsed (vreg_read_write at 64 and 128 bits, vreg_write_write): each
   would otherwise hold every value the register held before it. *)
val vreg_collapse =
  combinTheory.UPDATE_EQ ::
  vreg_write_write :: word_and_and_same :: EQT_INTRO vreg_index_lt ::
  CONJUNCT1 (SPEC_ALL boolTheory.COND_CLAUSES) ::
  int_mod_w2n_5_unfolded :: fmod_int_w2n_5_unfolded :: fmod_int_w2n_5_add_unfolded ::
  map (fn n =>
         let val th = vreg_read_write
                      |> INST_TYPE [alpha |-> fcpSyntax.mk_int_numeric_type n,
                                    beta |-> fcpSyntax.mk_int_numeric_type 2048]
                      |> INST [``k:num`` |-> numSyntax.term_of_int (n - 1)]
         in MP th (EQT_ELIM (EVAL (fst (dest_imp (concl th))))) end)
      [64, 128] @
  extract_w2w_vreg

(* One step of the evaluation of the term select picks from the goal: a load
   or store rewritten, or else a slice of evaluation. With abbrev, a store
   leaves its state abbreviated (abbrev_store). The tactic after follows
   each slice. *)
fun mem_step_tac abbrev after select : tactic = fn (asms, g) =>
  let
    val t = select g
  in
    if aslEvalLib.is_value_singleton t then ALL_TAC (asms, g) else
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
      (* Evaluation runs when the tactic is given its context, so the
         compset is set then, not when the goal is. *)
      (fn ctx =>
        let
          val old = !aslEvalLib.exec_compset
          val () = aslEvalLib.exec_compset := mem_cmp
          val r = (aslEvalLib.exec_step_tac select THEN after) (asms, g) ctx
                  handle e => (aslEvalLib.exec_compset := old; raise e)
        in
          aslEvalLib.exec_compset := old; r
        end)
  end

(* The bounds of the reads of 4 and 8 bytes in the goal, as assumptions
   of it, for bit-blasting with the reads as unknown words. *)
val READ_BOUNDS_TAC : tactic = fn (asms, g) =>
  let
    fun bound t =
      case strip_comb t of
        (c, [_, k, _, _]) =>
          if not (same_const c read_bytes_tm) then NONE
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
val MEM_STEP_TAC = mem_step_tac false ALL_TAC (lhs o fst o dest_conj o snd o dest_exists)

(* MEM_STEP_TAC for instructions of many stores (the multiple-structure
   stores, say), each store's state abbreviated; unabbrev_all_tac gives the
   states back once evaluation is over. *)
val MEM_ABBREV_STEP_TAC = mem_step_tac true ALL_TAC (lhs o fst o dest_conj o snd o dest_exists)

(* MEM_STEP_TAC for instructions of many loads into vector registers (the
   structure loads), each slice of evaluation followed by vreg_collapse,
   abbrev_vreg_values and abbrev_masks. *)
val MEM_LOAD_STEP_TAC =
  mem_step_tac false (PURE_REWRITE_TAC vreg_collapse THEN abbrev_vreg_values THEN abbrev_masks)
    (lhs o fst o dest_conj o snd o dest_exists)

(* The close of a structure load: arm64-hol's registers against the
   specification's, one register at a time. *)

(* state_rel's equations but vreg_rel's, which a load's close states as
   vreg_rel_words. *)
val rel_no_vreg =
  List.filter (fn th => not (aconv (concl th) (concl vreg_rel_def))) aslEvalLib.rel_simps

val vreg_index_eq_sym = CONV_RULE (RAND_CONV (REWR_CONV EQ_SYM_EQ)) vreg_index_eq

(* LASTGOAL, but nothing on no goals: a case of an encoding arm64-hol
   rejects has none left by then. *)
fun LASTGOAL_IF_ANY tac gl = if null gl then ALL_LT gl else LASTGOAL tac gl

(* Whether register r is the one a load wrote, r substituted where it is. *)
fun REG_CASE_TAC q =
  (Cases_on q >>> HEADGOAL (pop_assum (SUBST_ALL_TAC o SYM))) >>
  simp [wordsTheory.WORD_EQ_ADD_LCANCEL, word_add_eq_self]

(* The specification's insertions of elements (Elem_set's word_modify) as
   bit_field_insert, and chains of them as the OR of the shifted elements
   (insert_chain_<esize>_<elements>, those of 64-bit arrangements under
   their zero-extension first). *)
val BFI_INTRO_CONV =
  RATOR_CONV (REWR_CONV (GSYM (SPEC_ALL wordsTheory.bit_field_insert_def)))

val insert_chains =
  [insert_chain_8_8_w2w, insert_chain_16_4_w2w, insert_chain_32_2_w2w, insert_chain_64_1_w2w,
   insert_chain_8_16, insert_chain_16_8, insert_chain_32_4, insert_chain_64_2,
   insert_chain_8_8, insert_chain_16_4, insert_chain_32_2]

(* A read of the low 128 bits of a register after a 64-bit write: the
   ARB choice's zero-extension (extract_w2w_wide), and the other's
   word_modify of the register masked, whose mask clears the low 128 bits
   (vreg_read_write_zext). *)
val extract_w2w_64_128 =
  let val th = extract_w2w_wide
               |> INST_TYPE [alpha |-> fcpSyntax.mk_int_numeric_type 64,
                             beta |-> fcpSyntax.mk_int_numeric_type 2048,
                             gamma |-> fcpSyntax.mk_int_numeric_type 128]
               |> INST [``k:num`` |-> ``127n``]
  in MP th (EQT_ELIM (EVAL (fst (dest_imp (concl th))))) end

local
  fun zext lemma t =
    let val th = PART_MATCH (lhs o rand) lemma t
    in MP th (EQT_ELIM (EVAL (fst (dest_imp (concl th))))) end
  val zexts = zext vreg_read_write_zext ORELSEC zext vreg_read_write_zext_field
in
  (* The field as the specification writes it or as simplified, and the
     mask first or second. *)
  val VREG_ZEXT_CONV : conv =
    zexts ORELSEC
    (RAND_CONV (RAND_CONV (REWR_CONV wordsTheory.WORD_AND_COMM)) THENC zexts)
end

(* vreg_read_write_low at 128 bits. *)
val vreg_read_write_128 =
  let val th = vreg_read_write_low
               |> INST_TYPE [alpha |-> fcpSyntax.mk_int_numeric_type 128,
                             beta |-> fcpSyntax.mk_int_numeric_type 2048]
               |> INST [``k:num`` |-> ``127n``]
  in MP th (EQT_ELIM (EVAL (fst (dest_imp (concl th))))) end


(* A single element's insertion into a register (a single-structure load
   of one lane) as the register masked OR the element shifted: proved by
   bit-blasting once for each field and types. *)
local
  val memo = ref ([] : ((int * int * hol_type * hol_type) * thm) list)
  fun same (h, l, a, w) (h', l', a', w') =
    h = h' andalso l = l' andalso Type.compare (a, a') = EQUAL andalso
    Type.compare (w, w') = EQUAL
in
  fun BFI_OR_CONV t =
    let
      val (h, l, a, w) = wordsSyntax.dest_bit_field_insert t
      val key = (numSyntax.int_of_term h, numSyntax.int_of_term l, type_of a, type_of w)
      val th =
        case List.find (fn (k, _) => same k key) (!memo) of
          SOME (_, th) => th
        | NONE =>
          let
            val (hn, ln, aty, wty) = key
            val ity = wordsSyntax.dest_word_type wty
            val n = Arbnum.toInt (fcpSyntax.dest_numeric_type ity)
            val av = mk_var ("a", aty)
            val wv = mk_var ("w", wty)
            val pow = fn k => Arbnum.pow (Arbnum.two, Arbnum.fromInt k)
            val mask = Arbnum.* (Arbnum.- (pow (hn - ln + 1), Arbnum.one), pow ln)
            val keep = Arbnum.- (Arbnum.- (pow n, Arbnum.one), mask)
            val rhs = wordsSyntax.mk_word_or
                        (wordsSyntax.mk_word_and
                           (wordsSyntax.mk_n2w (numSyntax.mk_numeral keep, ity), wv),
                         wordsSyntax.mk_word_lsl (wordsSyntax.mk_w2w (av, ity), l))
            val th = blastLib.BBLAST_PROVE
                       (mk_eq (wordsSyntax.mk_bit_field_insert (h, l, av, wv), rhs))
          in
            memo := (key, th) :: !memo; th
          end
    in
      INST [mk_var ("a", type_of a) |-> a, mk_var ("w", type_of w) |-> w] th
    end
    handle HOL_ERR _ => raise UNCHANGED
end

(* w2w_lsl_w2w where its widths allow it. *)
val W2W_LSL_W2W_CONV : conv = fn t =>
  let val th = PART_MATCH (lhs o rand) w2w_lsl_w2w t
  in MP th (EQT_ELIM (EVAL (fst (dest_imp (concl th))))) end

(* w2w_w2w_wide where its widths allow it. *)
val W2W_W2W_CONV : conv = fn t =>
  let val th = PART_MATCH (lhs o rand) w2w_w2w_wide t
  in MP th (EQT_ELIM (EVAL (fst (dest_imp (concl th))))) end

end
