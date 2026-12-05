structure aslCompleteLoadStoreWitnessLib =
struct

open HolKernel boolLib bossLib
open aslMemLemmasTheory aslCompleteLoadStoreAccessTheory

val pair_set_tm = ``Mem_set__2``
val transfer_cmp = computeLib.scrub_const (computeLib.copy aslMemLib.mem_cmp) pair_set_tm

fun ordinary_step goal ctx =
  let val old = !aslEvalLib.exec_compset
      val () = aslEvalLib.exec_compset := transfer_cmp
      val result = aslEvalLib.exec_step_tac (rand o lhs) goal ctx
        handle e => (aslEvalLib.exec_compset := old; raise e)
  in aslEvalLib.exec_compset := old; result end

fun result_lhs th =
  let val body = snd (dest_imp (concl th))
  in lhs (if is_exists body then snd (dest_exists body) else body) end

fun match_access t =
  List.find (fn th => can (match_term (result_lhs th)) t) [ordered_read_4, ordered_read_8, ordered_set_8, ordered_pair_read_8, ordered_pair_set_8]

val access_ss = srw_ss()
val state_rel_tm = ``state_rel s a``
val full_tm = ``arm64_asl_full a``

fun execute_step (asms,g) =
  let
    val free = free_varsl (g :: asms)
    val result = rand (lhs g)
    val access = case total (aslMemLib.mem_redex free) result of
                   SOME t => SOME t
                 | NONE => Lib.total (find_term (fn t =>
                     let val (head,args) = strip_comb t
                     in same_const head pair_set_tm andalso length args = 7 andalso
                        List.all (fn v => tmem v free) (free_vars t) end)) result
    val selected = Option.mapPartial (fn t => Option.map (pair t) (match_access t)) access
  in
  case selected of
    NONE => ordinary_step (asms,g)
  | SOME (access, lemma) =>
      let val a = rand access
          val s = aslMemLib.mem_state asms a
          val v = Lib.first (fn v => fst (dest_var v) = "s") (free_vars (concl lemma))
          val (si, sty) = match_term v s
          val form = INST si (INST_TYPE sty lemma)
          val (ti, ty) = match_term (result_lhs form) access
          val th = INST ti (INST_TYPE ty form)
          val facts = List.filter (fn tm => can (match_term state_rel_tm) tm orelse
                     can (match_term full_tm) tm) asms
          val rewrites = List.concat (map (fst o aslEvalLib.assum_facts o ASSUME) facts)
          val h = fst (dest_imp (concl th))
          val checked = TAC_PROOF ((facts,h), FULL_SIMP_TAC access_ss
                           (plain_acc_def :: aslEvalLib.rel_simps @ rewrites))
          val eq = MP th checked
      in
        (if is_exists (concl eq) then CHOOSE_THEN (fn th => PURE_ONCE_REWRITE_TAC [th]) eq
         else PURE_ONCE_REWRITE_TAC [eq]) (asms,g)
      end
  end

end
