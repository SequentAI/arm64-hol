Theory arm64Step
Ancestors arm64Isa words
Libs blastLib wordsLib

Triviality decode_when_encoded:
  encode i = SOME w ⇒
  (decode feat w = SOME i ⇔ classify feat w = SOME i)
Proof
  rw[decode_def] >> Cases_on `classify feat w` >> gvs[AllCaseEqs()] >>
  eq_tac >> strip_tac >> gvs[]
QED

Triviality encode_guard:
  ((if rejected then NONE else SOME enc) = SOME w) ⇔ ¬rejected ∧ enc = w
Proof
  Cases_on `rejected` >> simp[]
QED

val word_eq_cond =
  SIMP_CONV bool_ss [COND_RAND] ``(x:word32) = (if b then y else z)``

val prepare_decode_tac =
  strip_tac >>
  drule_then (fn th => PURE_ONCE_REWRITE_TAC [th]) decode_when_encoded >>
  gvs[encode_def, single_encoding_def, writeback_ok_def, writes_back_def,
      encode_guard]

val classification = SIMP_CONV bool_ss
  [classify_def, classify_simd_def, LET_THM, bit_op_base_def,
   cssc_unary_base_def, simd_transfer_base_def, fp_unary_base_def,
   fp_binary_base_def, aes_base_def]
  ``classify feat (w:word32)``

val open_classifier_tac = CONV_TAC (LAND_CONV
  (RAND_CONV (SIMP_CONV bool_ss
     [simd_transfer_base_def, fp_unary_base_def, fp_binary_base_def,
      mem_base_def, reg_fields_def, insert_field_def, flag_field_def]) THENC
   REWR_CONV classification))

(* Decide only the guards encountered along the selected decoder path. *)
fun classify_guards (asms, g) =
  let
    val guard_simps = SIMP_CONV (bool_ss ++ wordsLib.WORD_GROUND_ss)
      (map ASSUME asms)
    val bit_guards = simpLib.std_conv_ss {
      name = "decoder masks",
      pats = [``(x:word32) = y``, ``word_bit k (w:word32)``],
      conv = blastLib.BBLAST_CONV
    }
    val guard = guard_simps THENC SIMP_CONV (bool_ss ++ bit_guards) [word_eq_cond]
    fun select tm =
      if not (is_cond tm) then REFL tm
      else
        let
          val branch = (RATOR_CONV (RATOR_CONV (RAND_CONV guard)) THENC
                        COND_CONV) tm
        in
          TRANS branch (select (rhs (concl branch)))
        end
  in
    CONV_TAC (LAND_CONV select) (asms, g)
  end

val decode_of_encode_tac =
  prepare_decode_tac >>
  open_classifier_tac >>
  classify_guards >>
  (simp[optionTheory.SOME_11, arm64_instr_11] >> blastLib.BBLAST_TAC)

Theorem decode_of_encode_nop:
  encode Nop = SOME w ⇒ decode feat w = SOME Nop
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_move_wide:
  encode (MoveWide sf opc hw d imm) = SOME w ⇒
  decode feat w = SOME (MoveWide sf opc hw d imm)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_logical_imm:
  encode (LogicalImm sf opc N immr imms d n) = SOME w ⇒
  decode feat w = SOME (LogicalImm sf opc N immr imms d n)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_logical_reg:
  encode (LogicalReg sf opc invert shift d n m amount) = SOME w ⇒
  decode feat w = SOME (LogicalReg sf opc invert shift d n m amount)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_add_shift:
  encode (AddShift sf sub setflags shift d n m amount) = SOME w ⇒
  decode feat w = SOME (AddShift sf sub setflags shift d n m amount)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_add_imm:
  encode (AddImm sf sub setflags shift d n imm) = SOME w ⇒
  decode feat w = SOME (AddImm sf sub setflags shift d n imm)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_bitfield:
  encode (Bitfield sf opc d n immr imms) = SOME w ⇒
  decode feat w = SOME (Bitfield sf opc d n immr imms)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_extract:
  encode (Extract sf d n m amount) = SOME w ⇒
  decode feat w = SOME (Extract sf d n m amount)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_variable_shift:
  encode (VariableShift sf shift d n m) = SOME w ⇒
  decode feat w = SOME (VariableShift sf shift d n m)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_divide:
  encode (Divide sf signed d n m) = SOME w ⇒
  decode feat w = SOME (Divide sf signed d n m)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_mul_high:
  encode (MulHigh signed d n m) = SOME w ⇒
  decode feat w = SOME (MulHigh signed d n m)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_mul_add:
  encode (MulAdd sf sub d n m a) = SOME w ⇒
  decode feat w = SOME (MulAdd sf sub d n m a)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_select:
  encode (Select sf opc d n m cond) = SOME w ⇒
  decode feat w = SOME (Select sf opc d n m cond)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_cond_compare:
  encode (CondCompare sf sub imm n y cond nzcv_bits) = SOME w ⇒
  decode feat w = SOME (CondCompare sf sub imm n y cond nzcv_bits)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_add_carry:
  encode (AddCarry sf sub setflags d n m) = SOME w ⇒
  decode feat w = SOME (AddCarry sf sub setflags d n m)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_branch_imm:
  encode (BranchImm link imm) = SOME w ⇒
  decode feat w = SOME (BranchImm link imm)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_bcond:
  encode (BCond cond imm) = SOME w ⇒
  decode feat w = SOME (BCond cond imm)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_br:
  encode (Br n) = SOME w ⇒
  decode feat w = SOME (Br n)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_pc_address:
  encode (PcAddress page d imm) = SOME w ⇒
  decode feat w = SOME (PcAddress page d imm)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_mem_imm_scaled:
  encode (MemImm F opc memsz t n (Scaled imm)) = SOME w ⇒
  decode feat w = SOME (MemImm F opc memsz t n (Scaled imm))
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_mem_imm_unscaled:
  encode (MemImm F opc memsz t n (Unscaled Offset imm)) = SOME w ⇒
  decode feat w = SOME (MemImm F opc memsz t n (Unscaled Offset imm))
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_fmov_w:
  feat.asimd ∧
  encode (SimdTransfer FmovW d n) = SOME w ⇒
  decode feat w = SOME (SimdTransfer FmovW d n)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_fmov_x:
  feat.asimd ∧
  encode (SimdTransfer FmovX d n) = SOME w ⇒
  decode feat w = SOME (SimdTransfer FmovX d n)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_fmov_to_d:
  feat.asimd ∧
  encode (SimdTransfer FmovToD d n) = SOME w ⇒
  decode feat w = SOME (SimdTransfer FmovToD d n)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_fmov_to_s:
  feat.asimd ∧
  encode (SimdTransfer FmovToS d n) = SOME w ⇒
  decode feat w = SOME (SimdTransfer FmovToS d n)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_fmov_high_to_x:
  feat.asimd ∧
  encode (SimdTransfer FmovHighToX d n) = SOME w ⇒
  decode feat w = SOME (SimdTransfer FmovHighToX d n)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_fmov_x_to_high:
  feat.asimd ∧
  encode (SimdTransfer FmovXToHigh d n) = SOME w ⇒
  decode feat w = SOME (SimdTransfer FmovXToHigh d n)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_fmov_d:
  feat.asimd ∧
  encode (ScalarFpUnary FmovD d n) = SOME w ⇒
  decode feat w = SOME (ScalarFpUnary FmovD d n)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_fabs:
  feat.asimd ∧
  encode (ScalarFpUnary Fabs d n) = SOME w ⇒
  decode feat w = SOME (ScalarFpUnary Fabs d n)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_fneg:
  feat.asimd ∧
  encode (ScalarFpUnary Fneg d n) = SOME w ⇒
  decode feat w = SOME (ScalarFpUnary Fneg d n)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_fsqrt:
  feat.asimd ∧
  encode (ScalarFpUnary Fsqrt d n) = SOME w ⇒
  decode feat w = SOME (ScalarFpUnary Fsqrt d n)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_fadd:
  feat.asimd ∧
  encode (ScalarFpBinary Fadd d n m) = SOME w ⇒
  decode feat w = SOME (ScalarFpBinary Fadd d n m)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_fsub:
  feat.asimd ∧
  encode (ScalarFpBinary Fsub d n m) = SOME w ⇒
  decode feat w = SOME (ScalarFpBinary Fsub d n m)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_fmul:
  feat.asimd ∧
  encode (ScalarFpBinary Fmul d n m) = SOME w ⇒
  decode feat w = SOME (ScalarFpBinary Fmul d n m)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_fdiv:
  feat.asimd ∧
  encode (ScalarFpBinary Fdiv d n m) = SOME w ⇒
  decode feat w = SOME (ScalarFpBinary Fdiv d n m)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_fp_compare:
  feat.asimd ∧
  encode (ScalarFpCompare signal_all zero n m) = SOME w ⇒
  decode feat w = SOME (ScalarFpCompare signal_all zero n m)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_fp_from_gpr:
  feat.asimd ∧
  encode (ScalarFpFromGpr sf unsigned d n) = SOME w ⇒
  decode feat w = SOME (ScalarFpFromGpr sf unsigned d n)
Proof
  decode_of_encode_tac
QED

Theorem decode_of_encode_fp_to_gpr:
  feat.asimd ∧
  encode (ScalarFpToGpr sf d n) = SOME w ⇒
  decode feat w = SOME (ScalarFpToGpr sf d n)
Proof
  decode_of_encode_tac
QED

Theorem step_decoded:
  s.pc && 3w = 0w ∧
  access_ok functional_storage Execute 4 s s.pc ∧
  decode feat (fetch functional_storage s) = SOME i ⇒
  step feat s = execute_with functional_storage i s
Proof
  simp[step_def, step_with_def]
QED

fun export_steps (name, instr) =
  let
    val execution =
      SIMP_CONV (srw_ss())
        [execute_with_def, LET_THM, branch_def, advance_def, write_arith_def,
         execute_mem_def, transfer_scale_def, indexed_addr_def, is_prefetch_def,
         mem_load_def, finish_mem_def, writes_back_def, put_loaded_def,
         load_extend_def, stored_value_def, simd_extract_def]
        ``execute_with ops ^instr s``
    val step =
      Q.INST [`i` |-> `^instr`] step_decoded |>
      PURE_REWRITE_RULE [execution]
  in
    save_thm ("execute_" ^ name, execution);
    ignore (save_thm ("step_" ^ name, step))
  end

val _ = List.app export_steps
  [("nop", ``Nop``),
   ("move_wide", ``MoveWide sf opc hw d imm``),
   ("logical_imm", ``LogicalImm sf opc N immr imms d n``),
   ("logical_reg", ``LogicalReg sf opc invert shift d n m amount``),
   ("add_shift", ``AddShift sf sub setflags shift d n m amount``),
   ("add_imm", ``AddImm sf sub setflags shift d n imm``),
   ("bitfield", ``Bitfield sf opc d n immr imms``),
   ("extract", ``Extract sf d n m amount``),
   ("variable_shift", ``VariableShift sf shift d n m``),
   ("divide", ``Divide sf signed d n m``),
   ("mul_high", ``MulHigh signed d n m``),
   ("mul_add", ``MulAdd sf sub d n m a``),
   ("select", ``Select sf opc d n m cond``),
   ("cond_compare", ``CondCompare sf sub imm n y cond nzcv_bits``),
   ("add_carry", ``AddCarry sf sub setflags d n m``),
   ("branch_imm", ``BranchImm link imm``),
   ("bcond", ``BCond cond imm``),
   ("br", ``Br n``),
   ("pc_address", ``PcAddress page d imm``),
   ("fmov_w", ``SimdTransfer FmovW d n``),
   ("fmov_x", ``SimdTransfer FmovX d n``),
   ("fmov_to_d", ``SimdTransfer FmovToD d n``),
   ("fmov_to_s", ``SimdTransfer FmovToS d n``),
   ("fmov_high_to_x", ``SimdTransfer FmovHighToX d n``),
   ("fmov_x_to_high", ``SimdTransfer FmovXToHigh d n``),
   ("fmov_d", ``ScalarFpUnary FmovD d n``),
   ("fabs", ``ScalarFpUnary Fabs d n``),
   ("fneg", ``ScalarFpUnary Fneg d n``),
   ("fsqrt", ``ScalarFpUnary Fsqrt d n``),
   ("fadd", ``ScalarFpBinary Fadd d n m``),
   ("fsub", ``ScalarFpBinary Fsub d n m``),
   ("fmul", ``ScalarFpBinary Fmul d n m``),
   ("fdiv", ``ScalarFpBinary Fdiv d n m``),
   ("fp_compare", ``ScalarFpCompare signal_all zero n m``),
   ("fp_from_gpr", ``ScalarFpFromGpr sf unsigned d n``),
   ("fp_to_gpr", ``ScalarFpToGpr sf d n``),
   ("load_scaled", ``MemImm F 1w memsz t n (Scaled imm)``),
   ("store_scaled", ``MemImm F 0w memsz t n (Scaled imm)``),
   ("load_unscaled", ``MemImm F 1w memsz t n (Unscaled Offset imm)``),
   ("store_unscaled", ``MemImm F 0w memsz t n (Unscaled Offset imm)``)]
