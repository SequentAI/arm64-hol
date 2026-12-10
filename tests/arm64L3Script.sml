Theory arm64L3
Ancestors arm64Native arm8_step machine_ieee binary_ieee binaryFloatGrid binary64Arith binary64Flags binary64
Libs wordsLib utilsLib arm64NativeCaseLib Import intReduce cv_transLib

Definition l3_state_def:
  l3_state (s:arm64_state) =
    (ARB : arm8_state) with <|
      PC := s.pc;
      REG := s.regs;
      MEM := s.mem;
      FP_REG := (λr. w2w (s.vregs r));
      FPCR := w2w s.fpcr;
      FPSR := w2w s.fpsr;
      SP_EL0 := s.sp;
      PSTATE := <| EL := 0w; SPS := F; N := FST s.nzcv;
                   Z := FST (SND s.nzcv); C := FST (SND (SND s.nzcv));
                   V := SND (SND (SND s.nzcv)) |>;
      SCTLR_EL1 := <| A := F; E0E := F; EE := F; SA := F; SA0 := F;
                       sctlrtype'rst := 0w |>;
      TCR_EL1 := <| TBI0 := F; TBI1 := F; tcr_el1'rst := 0w |>;
      branch_hint := NONE;
      exception := NoException |>
End

Definition l3_observation_def:
  l3_observation (s:arm8_state) ((pc,sp,nzcv_bits,link,regs,vectors,data) : observation) ⇔
    s.PC = pc ∧ s.SP_EL0 = sp ∧ s.REG 30w = link ∧
    bits_of_nzcv (s.PSTATE.N,s.PSTATE.Z,s.PSTATE.C,s.PSTATE.V) = nzcv_bits ∧
    GENLIST (λi. s.REG (n2w i : word5)) 4 = regs ∧
    GENLIST (λi. s.MEM (n2w (4096 + i) : word64)) 64 = data
End

Definition l3_agrees_def:
  l3_agrees ((w,instr,before,after) : native_case) ⇔
    case NextStateARM8 (l3_state (abstract_state (test_state w before))) of
      NONE => F
    | SOME s => l3_observation s after
End

Definition l3_fp_agrees_def:
  l3_fp_agrees (control,status,final_status)
      ((w,instr,before,(pc,sp,nzcv,link,regs,vectors,data)) : native_case) ⇔
    let input = test_state w before with <| fpcr := control; fpsr := status |>
    in case NextStateARM8 (l3_state (abstract_state input)) of
         NONE => F
       | SOME s =>
           l3_observation s (pc,sp,nzcv,link,regs,vectors,data) ∧
           s.FPCR = w2w control ∧ s.FPSR = w2w final_status ∧
           GENLIST (λi. s.FP_REG (n2w i : word5)) 4 =
             MAP (λv:word128. w2w v) vectors
End

(* At the pinned L3 revision, v8-iset.spec passes opcode bit 10 as
   count_clz. CLZ has that bit clear and is executed as CLS. These zero
   inputs distinguish the two instructions at both register widths. *)
Definition l3_clz_is_cls_def:
  l3_clz_is_cls ((w,instr,before,after) : native_case) ⇔
    case instr of
      BitOp sf Clz d n => d = 0w ∧ n = 1w ∧
        EL 1 (FST (SND (SND (SND (SND before))))) = 0w ∧
        EL 0 (FST (SND (SND (SND (SND after))))) = (if sf then (64w:word64) else (32w:word64)) ∧
        (case NextStateARM8 (l3_state (abstract_state (test_state w before))) of
           NONE => F
         | SOME s => s.PC = 260w ∧ s.REG 0w = if sf then 63w else 31w)
    | _ => F
End

Triviality restore_fp64_bits:
  (I ## float_to_fp64) ((I ## fp64_to_float) p) = p
Proof
  Cases_on `p` >> simp[float_to_fp64_fp64_to_float]
QED

Triviality l3_fp64_arithmetic:
  (f64_is_finite a ∧ f64_is_finite b ⇒
    fp64_add_with_flags m a b = f64_add_finite m a b) ∧
  (f64_is_finite a ∧ f64_is_finite b ⇒
    fp64_sub_with_flags m a b = f64_add_finite m a (b ?? 0x8000000000000000w)) ∧
  (f64_is_finite a ∧ f64_is_finite b ⇒
    fp64_mul_with_flags m a b = f64_mul_finite m a b) ∧
  (f64_is_finite a ∧ f64_is_finite b ∧ ¬f64_is_zero b ⇒
    fp64_div_with_flags m a b = f64_div_finite m a b) ∧
  (f64_is_finite a ∧ ¬f64_is_zero a ∧ ¬f64_sign a ⇒
    fp64_sqrt_with_flags m a = f64_sqrt_positive m a)
Proof
  rpt conj_tac >> strip_tac >>
  asm_simp_tac bool_ss
    [fp64_add_with_flags_def, fp64_sub_with_flags_def, fp64_mul_with_flags_def,
     fp64_div_with_flags_def, fp64_sqrt_with_flags_def, combinTheory.o_THM,
     GSYM f64_add_finite_correct, GSYM f64_sub_finite_correct,
     GSYM f64_mul_finite_correct, GSYM f64_div_finite_correct,
     GSYM f64_sqrt_positive_correct, restore_fp64_bits]
QED

(* The conditional IEEE rewrites need their own evaluation at the head. *)
val fp64_eval = computeLib.copy (computeLib.the_compset ())
  |> computeLib.add_thms [l3_fp64_arithmetic]
  |> computeLib.add_conv (``f64_is_finite``, 1, cv_eval)
  |> computeLib.add_conv (``f64_is_zero``, 1, cv_eval)
  |> computeLib.add_conv (``f64_sign``, 1, cv_eval)
  |> computeLib.add_conv (``f64_add_finite``, 3, cv_eval)
  |> computeLib.add_conv (``f64_mul_finite``, 3, cv_eval)
  |> computeLib.add_conv (``f64_div_finite``, 3, cv_eval)
  |> computeLib.add_conv (``f64_sqrt_positive``, 2, cv_eval)
  |> computeLib.CBV_CONV;

(* Register the recursive equation before importing rules that call it. *)
val {Thy, T = types, C = constants, N} = Import.gen_inventory {thyname = "arm8"};
fun is_crc_primitive name = name = "Poly32Mod2_loop_def_primitive";
val l3_compset = computeLib.copy (computeLib.the_compset ())
  (* Imported rules capture the entries for constants they call. *)
  |> (fn cs => foldl (fn ((tm, arity), acc) =>
        computeLib.add_conv (tm, arity, fp64_eval) (computeLib.scrub_const acc tm)) cs
        [(``fp64_add_with_flags``, 3), (``fp64_sub_with_flags``, 3),
         (``fp64_mul_with_flags``, 3), (``fp64_div_with_flags``, 3),
         (``fp64_sqrt_with_flags``, 2)])
  |> (fn cs => computeLib.scrub_const cs ``Poly32Mod2_loop``)
  |> utilsLib.add_theory ([arm8Theory.Poly32Mod2_loop_def],
       {Thy = Thy, T = types, C = List.filter (not o is_crc_primitive) constants, N = N})
  |> computeLib.add_thms
    (map snd (List.filter (not o is_crc_primitive o fst) (DB.definitions "arm8")) @
     [arm64IsaCvTheory.lookup_word_def, arm64IsaCvTheory.lookup_default_def,
      fp_compare_bits, fp_real_lt_def, fp_magnitude_lt_def,
      fp_is_nan_bits, fp_is_infinite_bits, fp_is_zero_bits, fp_is_signalling_bits,
      float_abs_def, float_negate_def, float_to_fp64_def, fp64_equal_def, fp64_lessThan_def,
      float_equal_def, float_less_than_def, clear_flags_def, fp64_to_float_def,
      fp64_isNan_def, fp64_isSignallingNan_def]);

val l3_eval = REWRITE_CONV [l3_agrees_def, l3_fp_agrees_def, l3_clz_is_cls_def, arm8_stepTheory.NextStateARM8_def, arm8Theory.Next_def]
  THENC computeLib.CBV_CONV l3_compset;

fun compare predicate name_prefix mismatch i =
  let
    val name = "native_case_" ^ Int.toString i
    val def = case_def i
    val statement = mk_comb (predicate, rhs (concl def))
    val observed = l3_eval statement
      handle HOL_ERR err =>
        raise Fail (name ^ ": l3_eval failed: " ^ Feedback.format_ERR err)
    val value = rhs (concl observed)
    val result =
      if aconv value T then EQT_ELIM observed
      else if aconv value F then raise Fail (name ^ ": " ^ mismatch)
      else let val residual = term_to_string value
           in raise Fail (name ^ ": incomplete l3_eval compset evaluation: " ^
                          String.substring (residual, 0, Int.min (size residual, 512))) end
  in
    ignore (save_thm (name_prefix ^ name, PURE_REWRITE_RULE [GSYM def] result))
  end;

fun cases def = map numSyntax.int_of_term (fst (listSyntax.dest_list (rhs (concl def))));

val () = List.app (compare ``l3_clz_is_cls`` "l3_clz_is_cls_"
  "L3 CLZ discrepancy witness failed") (cases arm64NativeCasesTheory.native_l3_clz_zero_def);
(* CRCExt is independent of the reflected recurrence in arm64Crypto. *)
val () = List.app (compare ``l3_agrees`` "l3_crc_agrees_"
  "L3 hardware value mismatch") (cases arm64NativeCasesTheory.native_crc_cases_def);
val () = List.app (compare ``l3_agrees`` "l3_agrees_"
  "L3 hardware value mismatch") (cases arm64NativeCasesTheory.native_l3_cases_def);

val fp_inputs = fp_cases ();
fun compare_fp i =
  case List.find (fn (index, _) => i = index) fp_inputs of
    SOME (_, status) => compare ``l3_fp_agrees ^status`` "l3_fp_agrees_"
      "L3 scalar FP observation mismatch" i
  | NONE => raise Fail "no scalar FP status for L3 case";

val () = List.app compare_fp (cases arm64NativeCasesTheory.native_fp_l3_cases_def);
