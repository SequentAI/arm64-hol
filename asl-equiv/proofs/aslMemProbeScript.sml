Theory aslMemProbe
Ancestors aslLemmas arm64Isa
Libs aslEvalLib

val _ = aslEvalLib.trace := true;



fun frontier t =
  if pred_setSyntax.is_bigunion t then
    let val x = pred_setSyntax.dest_bigunion t
    in if pred_setSyntax.is_image x then frontier (snd (pred_setSyntax.dest_image x)) else t end
  else t;

fun run name hyps tm =
  let
    val (fs, eqs) = (List.concat ## List.concat)
                      (ListPair.unzip (map (aslEvalLib.assum_facts o ASSUME) hyps))
    val t0 = Time.now ()
    val th = aslEvalLib.exec_with NONE fs eqs tm
  in
    print ("\nRESULT " ^ name ^ " time " ^ Time.toString (Time.- (Time.now (), t0)) ^
           " size " ^ Int.toString (term_size (rhs (concl th))) ^ "\n");
    print_term (frontier (rhs (concl th))); print "\nFULL\n"; print_thm th; print "\nEND RESULT\n"
  end;

val acc_facts = map (fn q => Parse.Term q) [
  `acc.AccessDescriptor_acctype = AccessType_GPR`, `acc.AccessDescriptor_el = 0w`,
  `acc.AccessDescriptor_ss = SS_NonSecure`, `¬acc.AccessDescriptor_acqsc`,
  `¬acc.AccessDescriptor_acqpc`, `¬acc.AccessDescriptor_relsc`,
  `¬acc.AccessDescriptor_limitedordered`, `¬acc.AccessDescriptor_exclusive`,
  `¬acc.AccessDescriptor_atomicop`, `acc.AccessDescriptor_pan`,
  `¬acc.AccessDescriptor_transactional`, `¬acc.AccessDescriptor_nonfault`,
  `¬acc.AccessDescriptor_firstfault`, `¬acc.AccessDescriptor_first`,
  `¬acc.AccessDescriptor_contiguous`, `¬acc.AccessDescriptor_streamingsve`,
  `¬acc.AccessDescriptor_ls64`, `¬acc.AccessDescriptor_mops`, `¬acc.AccessDescriptor_rcw`,
  `¬acc.AccessDescriptor_rcws`, `¬acc.AccessDescriptor_a32lsmd`,
  `¬acc.AccessDescriptor_tagaccess`];
val base = [``arm64_asl_ok asl``, ``(asl:regstate sequential_state).memstate = asl_mem (s:arm64_state).mem``] @ acc_facts;
val asimd = map (fn t => if aconv t ``acc.AccessDescriptor_acctype = AccessType_GPR`` then ``acc.AccessDescriptor_acctype = AccessType_ASIMD`` else t) base;
fun al k = mk_eq (wordsSyntax.mk_word_extract (numSyntax.term_of_int (k-1), numSyntax.zero_tm, ``a:word64``, fcpSyntax.mk_int_numeric_type k), wordsSyntax.mk_n2w (numSyntax.zero_tm, fcpSyntax.mk_int_numeric_type k));
fun rd n ty = mk_comb (Parse.Term [QUOTE ("(Mem_read (a:word64) " ^ Int.toString n ^ " acc : (regstate, " ^ ty ^ ", exception) monadS)")], ``asl:regstate sequential_state``);
fun st n ty = mk_comb (Parse.Term [QUOTE ("(Mem_set (a:word64) " ^ Int.toString n ^ " acc (v:" ^ ty ^ ") : (regstate, unit, exception) monadS)")], ``asl:regstate sequential_state``);
val _ = run "read1" base (rd 1 "word8");
val _ = run "set1" base (st 1 "word8");
val _ = run "read2_al" (al 1 :: base) (rd 2 "word16");
val _ = run "read2_un" (mk_neg (al 1) :: base) (rd 2 "word16");
val _ = run "read4_al" (al 2 :: base) (rd 4 "word32");
val _ = run "read4_un" (mk_neg (al 2) :: base) (rd 4 "word32");
val _ = run "set4_al" (al 2 :: base) (st 4 "word32");
val _ = run "read16_al16" (al 4 :: base) (rd 16 "word128");
val _ = run "read16_al8" (al 3 :: mk_neg (al 4) :: base) (rd 16 "word128");
val _ = run "read16_un" (mk_neg (al 3) :: base) (rd 16 "word128");
val _ = run "set16_al8" (al 3 :: mk_neg (al 4) :: base) (st 16 "word128");
val _ = run "asimd_read8_al" (al 3 :: asimd) (rd 8 "word64");
val _ = run "asimd_read16_al16" (al 4 :: asimd) (rd 16 "word128");
val _ = run "asimd_set16_un" (mk_neg (al 3) :: asimd) (st 16 "word128");
