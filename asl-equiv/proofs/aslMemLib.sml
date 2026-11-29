(* Evaluation of instructions that access memory: the specification's loads
   and stores are not evaluated but rewritten with the closed forms of
   aslMemLemmasTheory, as arm64-hol reads and writes memory. *)
structure aslMemLib =
struct

open HolKernel boolLib bossLib
open arm64AslTheory aslMemLemmasTheory

fun ERR f m = mk_HOL_ERR "aslMemLib" f m

(* The evaluator's definitions without the loads and stores, and with
   integer_subrange of a register number and prefetches in closed form. *)
val mem_cmp =
  List.foldl (fn (c, cmp) => computeLib.scrub_const cmp c)
    (computeLib.copy aslEvalLib.exec_cmp) [``Mem_read``, ``Mem_set``, ``Prefetch``]
  |> computeLib.add_thms [integer_subrange_w2n_5, Prefetch_returnS]

val reads = [(1, Mem_read_1), (2, Mem_read_2), (4, Mem_read_4), (8, Mem_read_8)]
val sets = [(1, Mem_set_1), (2, Mem_set_2), (4, Mem_set_4), (8, Mem_set_8),
            (16, Mem_set_16)]

(* A load or store of a state the goal fixes: Mem_read a n acc st or
   Mem_set a n acc v st, with no bound variable in it. *)
fun mem_redex fvs t =
  let
    fun is_redex t =
      let val (f, args) = strip_comb t
      in (same_const f ``Mem_read`` andalso length args = 4 orelse
          same_const f ``Mem_set`` andalso length args = 5) andalso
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
    val m = rhs (concl (QCONV (SIMP_CONV (srw_ss()) []) ``(^st).memstate``))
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
    val is_read = same_const f ``Mem_read``
    val n = intSyntax.int_of_term (el 2 args) |> Arbint.toInt
    val lemma = case assoc1 n (if is_read then reads else sets) of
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
    val hyps_th =
      TAC_PROOF ((rel_asms, fst (dest_imp (concl lemma))),
        FULL_SIMP_TAC (srw_ss())
          ([plain_acc_def, arm64_asl_ok_memstate, arm64_asl_ok_tagstate] @
           aslEvalLib.rel_simps))
  in
    MP lemma hyps_th
  end

(* One step of the evaluation of the term select picks from the goal: a load
   or store rewritten, or else a slice of evaluation. *)
fun mem_step_tac select : tactic = fn (asms, g) =>
  let
    val t = select g
  in
    case total (mem_redex (free_varsl (g :: asms))) t of
      SOME r =>
        let val th = mem_instance asms r
        in
          if is_exists (concl th) then
            CHOOSE_THEN (fn eq => PURE_ONCE_REWRITE_TAC [eq] THEN ASSUME_TAC eq) th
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

(* In a goal ∃asl'. t = {(Value (), asl')} ∧ ..., t. *)
val MEM_STEP_TAC = mem_step_tac (lhs o fst o dest_conj o snd o dest_exists)

end
