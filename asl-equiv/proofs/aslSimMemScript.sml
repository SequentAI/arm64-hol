(* The simulation of the A64 EL0 loads and stores: every general-register
   form arm64-hol has and every SIMD&FP store, single, pair and structure,
   from the simulations of each kind. *)
Theory aslSimMem
Ancestors
  aslSimMemLiteral aslSimMemImmScaled aslSimMemImmOffset aslSimMemImmPre
  aslSimMemImmPost aslSimMemImmUnpriv aslSimMemRegExt2 aslSimMemRegExt3
  aslSimMemRegExt6 aslSimMemRegExt7 aslSimMemPairOffset aslSimMemPairPre
  aslSimMemPairPost aslSimMemPairNonTemporal aslSimMemSimdScaled
  aslSimMemSimdOffset aslSimMemSimdPre aslSimMemSimdPost aslSimMemSimdRegExt2
  aslSimMemSimdRegExt3 aslSimMemSimdRegExt6 aslSimMemSimdRegExt7
  aslSimMemSimdPairOffset aslSimMemSimdPairPre aslSimMemSimdPairPost
  aslSimMemSimdPairNonTemporal aslSimMemMultiSt1 aslSimMemMultiSt1x2
  aslSimMemMultiSt1x3 aslSimMemMultiSt1x4 aslSimMemMultiSt2 aslSimMemMultiSt3
  aslSimMemMultiSt4 aslSimMemLaneB aslSimMemLaneH aslSimMemLaneS arm64Asl
  arm64Isa

(* The simulations of each kind, one per register width, sign and mode. *)
val sim_thms =
  List.concat (map (map snd o DB.theorems)
    ["aslSimMemLiteral", "aslSimMemImmScaled", "aslSimMemImmOffset",
     "aslSimMemImmPre", "aslSimMemImmPost", "aslSimMemImmUnpriv",
     "aslSimMemRegExt2", "aslSimMemRegExt3", "aslSimMemRegExt6",
     "aslSimMemRegExt7", "aslSimMemPairOffset", "aslSimMemPairPre",
     "aslSimMemPairPost", "aslSimMemPairNonTemporal", "aslSimMemSimdScaled",
     "aslSimMemSimdOffset", "aslSimMemSimdPre", "aslSimMemSimdPost",
     "aslSimMemSimdRegExt2", "aslSimMemSimdRegExt3", "aslSimMemSimdRegExt6",
     "aslSimMemSimdRegExt7", "aslSimMemSimdPairOffset", "aslSimMemSimdPairPre",
     "aslSimMemSimdPairPost", "aslSimMemSimdPairNonTemporal",
     "aslSimMemMultiSt1", "aslSimMemMultiSt1x2", "aslSimMemMultiSt1x3",
     "aslSimMemMultiSt1x4", "aslSimMemMultiSt2", "aslSimMemMultiSt3",
     "aslSimMemMultiSt4", "aslSimMemLaneB", "aslSimMemLaneH", "aslSimMemLaneS"])

(* An instruction arm64-hol cannot encode is never fetched. *)
Theorem asl_sim_unencoded:
  encode i = NONE ⇒ asl_sim i
Proof
  simp[asl_sim_def]
QED

(* The general-register loads and stores, in every addressing mode, and the
   SIMD&FP stores: single (opcodes 0 and 2), pair, multiple-structure and
   single-structure. *)
Definition asl_mem_instr_def:
  asl_mem_instr i ⇔
    (∃opc t imm. i = LoadLiteral F opc t imm) ∨
    (∃opc size t n imm. i = MemImm F opc size t n imm) ∨
    (∃opc size t n m ext scaled. i = MemReg F opc size t n m ext scaled) ∨
    (∃opc load mode t u n imm. i = MemPair F opc load mode t u n imm) ∨
    (∃size t n imm. i = MemImm T 0w size t n imm) ∨
    (∃size t n imm. i = MemImm T 2w size t n imm) ∨
    (∃size t n m ext scaled. i = MemReg T 0w size t n m ext scaled) ∨
    (∃size t n m ext scaled. i = MemReg T 2w size t n m ext scaled) ∨
    (∃opc mode t u n imm. i = MemPair T opc F mode t u n imm) ∨
    (∃q post m opc size t n. i = MemMulti q F post m opc size t n) ∨
    (∃q post m r opc sbit size t n. i = MemLane q F post m r opc sbit size t n)
End

(* Each addressing mode has its simulation, or arm64-hol cannot encode it. *)
val imm_tac =
  Cases_on `imm` >> simp sim_thms >>
  rename1 `Unscaled mode _` >> Cases_on `mode` >> simp sim_thms >>
  irule asl_sim_unencoded >>
  simp[arm64IsaTheory.encode_def, arm64IsaTheory.single_encoding_def]

val reg_tac =
  wordsLib.Cases_on_word_value `ext` >> simp sim_thms >>
  irule asl_sim_unencoded >> EVAL_TAC

Theorem asl_mem_sim:
  asl_mem_instr i ⇒ asl_sim i
Proof
  rw[asl_mem_instr_def]
  >- (wordsLib.Cases_on_word_value `opc` >> simp sim_thms)
  >- (wordsLib.Cases_on_word_value `opc` >> imm_tac)
  >- (wordsLib.Cases_on_word_value `opc` >> reg_tac)
  >- (wordsLib.Cases_on_word_value `opc` >> Cases_on `load` >> Cases_on `mode` >>
      simp sim_thms >> irule asl_sim_unencoded >>
      simp[arm64IsaTheory.encode_def, arm64IsaTheory.pair_ok_def])
  >- imm_tac
  >- imm_tac
  >- reg_tac
  >- reg_tac
  >- (wordsLib.Cases_on_word_value `opc` >> Cases_on `mode` >>
      simp sim_thms >> irule asl_sim_unencoded >>
      simp[arm64IsaTheory.encode_def, arm64IsaTheory.pair_ok_def])
  >- (Cases_on `q` >> Cases_on `post` >> wordsLib.Cases_on_word_value `opc` >>
      wordsLib.Cases_on_word_value `size` >> simp sim_thms >> irule asl_sim_unencoded >>
      simp[arm64IsaTheory.encode_def, arm64IsaTheory.multi_ok_def,
           arm64IsaTheory.multi_layout_def])
  >- (Cases_on `post` >> Cases_on `r` >> wordsLib.Cases_on_word_value `opc` >>
      simp sim_thms >> irule asl_sim_unencoded >>
      simp[arm64IsaTheory.encode_def, arm64IsaTheory.lane_ok_def])
QED
