(* The simulation of the A64 EL0 general-register loads and stores: every
   form arm64-hol has, from the simulations of each kind. *)
Theory aslSimMem
Ancestors
  aslSimMemLiteral aslSimMemImmScaled aslSimMemImmOffset aslSimMemImmPre
  aslSimMemImmPost aslSimMemImmUnpriv aslSimMemRegExt2 aslSimMemRegExt3
  aslSimMemRegExt6 aslSimMemRegExt7 aslSimMemPairOffset aslSimMemPairPre
  aslSimMemPairPost aslSimMemPairNonTemporal

(* The simulations of each kind, one per register width, sign and mode. *)
val sim_thms =
  List.concat (map (map snd o DB.theorems)
    ["aslSimMemLiteral", "aslSimMemImmScaled", "aslSimMemImmOffset",
     "aslSimMemImmPre", "aslSimMemImmPost", "aslSimMemImmUnpriv",
     "aslSimMemRegExt2", "aslSimMemRegExt3", "aslSimMemRegExt6",
     "aslSimMemRegExt7", "aslSimMemPairOffset", "aslSimMemPairPre",
     "aslSimMemPairPost", "aslSimMemPairNonTemporal"])

(* An instruction arm64-hol cannot encode is never fetched. *)
Theorem asl_sim_unencoded:
  encode i = NONE ⇒ asl_sim i
Proof
  simp[asl_sim_def]
QED

(* The general-register loads and stores, in every addressing mode. *)
Definition asl_mem_instr_def:
  asl_mem_instr i ⇔
    (∃opc t imm. i = LoadLiteral F opc t imm) ∨
    (∃opc size t n imm. i = MemImm F opc size t n imm) ∨
    (∃opc size t n m ext scaled. i = MemReg F opc size t n m ext scaled) ∨
    (∃opc load mode t u n imm. i = MemPair F opc load mode t u n imm)
End

Theorem asl_mem_sim:
  asl_mem_instr i ⇒ asl_sim i
Proof
  rw[asl_mem_instr_def]
  >- (wordsLib.Cases_on_word_value `opc` >> simp sim_thms)
  >- (wordsLib.Cases_on_word_value `opc` >> Cases_on `imm` >> simp sim_thms >>
      rename1 `Unscaled mode _` >> Cases_on `mode` >> simp sim_thms >>
      irule asl_sim_unencoded >>
      simp[arm64IsaTheory.encode_def, arm64IsaTheory.single_encoding_def])
  >- (wordsLib.Cases_on_word_value `opc` >> wordsLib.Cases_on_word_value `ext` >>
      simp sim_thms >> irule asl_sim_unencoded >> EVAL_TAC)
  >- (wordsLib.Cases_on_word_value `opc` >> Cases_on `load` >> Cases_on `mode` >>
      simp sim_thms >> irule asl_sim_unencoded >>
      simp[arm64IsaTheory.encode_def, arm64IsaTheory.pair_ok_def])
QED
