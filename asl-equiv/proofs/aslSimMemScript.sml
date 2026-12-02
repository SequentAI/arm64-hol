(* The simulation of the A64 EL0 loads and stores: every general-register
   and SIMD&FP form arm64-hol has, single, pair and structure, from the
   simulations of each kind. *)
Theory aslSimMem
Ancestors
  aslSimMemImmOffset aslSimMemImmPost aslSimMemImmPre aslSimMemImmScaled
  aslSimMemImmUnpriv aslSimMemLaneB aslSimMemLaneH aslSimMemLaneLdB1
  aslSimMemLaneLdB2 aslSimMemLaneLdB3 aslSimMemLaneLdB4 aslSimMemLaneLdH1
  aslSimMemLaneLdH2 aslSimMemLaneLdH3 aslSimMemLaneLdH4 aslSimMemLaneLdR1
  aslSimMemLaneLdR2 aslSimMemLaneLdR3 aslSimMemLaneLdR4 aslSimMemLaneLdS1
  aslSimMemLaneLdS2 aslSimMemLaneLdS3 aslSimMemLaneLdS4 aslSimMemLaneS
  aslSimMemLiteral aslSimMemMultiLd1B aslSimMemMultiLd1D aslSimMemMultiLd1H
  aslSimMemMultiLd1S aslSimMemMultiLd1x2B aslSimMemMultiLd1x2D
  aslSimMemMultiLd1x2H aslSimMemMultiLd1x2S aslSimMemMultiLd1x3B
  aslSimMemMultiLd1x3D aslSimMemMultiLd1x3H aslSimMemMultiLd1x3S
  aslSimMemMultiLd1x4B aslSimMemMultiLd1x4D aslSimMemMultiLd1x4H
  aslSimMemMultiLd1x4S aslSimMemMultiLd2B aslSimMemMultiLd2D
  aslSimMemMultiLd2H aslSimMemMultiLd2S aslSimMemMultiLd3B aslSimMemMultiLd3D
  aslSimMemMultiLd3H aslSimMemMultiLd3S aslSimMemMultiLd4B aslSimMemMultiLd4D
  aslSimMemMultiLd4H aslSimMemMultiLd4S aslSimMemMultiSt1 aslSimMemMultiSt1x2
  aslSimMemMultiSt1x3 aslSimMemMultiSt1x4 aslSimMemMultiSt2 aslSimMemMultiSt3
  aslSimMemMultiSt4 aslSimMemPairNonTemporal aslSimMemPairOffset
  aslSimMemPairPost aslSimMemPairPre aslSimMemRegExt2 aslSimMemRegExt3
  aslSimMemRegExt6 aslSimMemRegExt7 aslSimMemSimdLiteral
  aslSimMemSimdLoadOffset aslSimMemSimdLoadPost aslSimMemSimdLoadPre
  aslSimMemSimdLoadRegExt2 aslSimMemSimdLoadRegExt3 aslSimMemSimdLoadRegExt6
  aslSimMemSimdLoadRegExt7 aslSimMemSimdLoadScaled aslSimMemSimdOffset
  aslSimMemSimdPairLoadNonTemporal aslSimMemSimdPairLoadOffset
  aslSimMemSimdPairLoadPost aslSimMemSimdPairLoadPre
  aslSimMemSimdPairNonTemporal aslSimMemSimdPairOffset aslSimMemSimdPairPost
  aslSimMemSimdPairPre aslSimMemSimdPost aslSimMemSimdPre aslSimMemSimdRegExt2
  aslSimMemSimdRegExt3 aslSimMemSimdRegExt6 aslSimMemSimdRegExt7
  aslSimMemSimdScaled arm64Asl arm64Isa

(* The simulations of each kind: every aslSimMem* ancestor's theorems. *)
val sim_thms =
  List.concat (map (map snd o DB.theorems)
    (List.filter (String.isPrefix "aslSimMem") (ancestry "-")))

(* An instruction arm64-hol cannot encode is never fetched. *)
Theorem asl_sim_unencoded_both:
  encode i = NONE ⇒ asl_sim_both i
Proof
  simp[asl_sim_both_def, asl_sim_def, asl_sim_full_def]
QED

Theorem asl_sim_unencoded:
  encode i = NONE ⇒ asl_sim i
Proof
  metis_tac[asl_sim_unencoded_both, asl_sim_both_def]
QED

(* The general-register and SIMD&FP loads and stores, in every addressing
   mode: single, pair, multiple-structure and single-structure. *)
Definition asl_mem_instr_def:
  asl_mem_instr i ⇔
    (∃v opc t imm. i = LoadLiteral v opc t imm) ∨
    (∃v opc size t n imm. i = MemImm v opc size t n imm) ∨
    (∃v opc size t n m ext scaled. i = MemReg v opc size t n m ext scaled) ∨
    (∃v opc load mode t u n imm. i = MemPair v opc load mode t u n imm) ∨
    (∃q load post m opc size t n. i = MemMulti q load post m opc size t n) ∨
    (∃q load post m r opc sbit size t n. i = MemLane q load post m r opc sbit size t n)
End

(* Each addressing mode has its simulation, or arm64-hol cannot encode it. *)
val imm_tac =
  Cases_on `imm` >> simp sim_thms >>
  rename1 `Unscaled mode _` >> Cases_on `mode` >> simp sim_thms >>
  irule asl_sim_unencoded_both >>
  simp[arm64IsaTheory.encode_def, arm64IsaTheory.single_encoding_def]

val reg_tac =
  wordsLib.Cases_on_word_value `ext` >> simp sim_thms >>
  irule asl_sim_unencoded_both >> EVAL_TAC

val pair_tac =
  wordsLib.Cases_on_word_value `opc` >> Cases_on `load` >> Cases_on `mode` >>
  simp sim_thms >> irule asl_sim_unencoded_both >>
  simp[arm64IsaTheory.encode_def, arm64IsaTheory.pair_ok_def]

val multi_tac =
  Cases_on `q` >> Cases_on `post` >> wordsLib.Cases_on_word_value `opc` >>
  wordsLib.Cases_on_word_value `size` >> simp sim_thms >> irule asl_sim_unencoded_both >>
  simp[arm64IsaTheory.encode_def, arm64IsaTheory.multi_ok_def,
       arm64IsaTheory.multi_layout_def]

val lane_tac =
  Cases_on `post` >> Cases_on `r` >> wordsLib.Cases_on_word_value `opc` >>
  simp sim_thms >> irule asl_sim_unencoded_both >>
  simp[arm64IsaTheory.encode_def, arm64IsaTheory.lane_ok_def]

Theorem asl_mem_sim_both:
  asl_mem_instr i ⇒ asl_sim_both i
Proof
  rw[asl_mem_instr_def] >| [
    Cases_on `v` >> wordsLib.Cases_on_word_value `opc` >> simp sim_thms >>
    irule asl_sim_unencoded_both >> simp[arm64IsaTheory.encode_def],
    Cases_on `v` >> wordsLib.Cases_on_word_value `opc` >> imm_tac,
    Cases_on `v` >> wordsLib.Cases_on_word_value `opc` >> reg_tac,
    Cases_on `v` >| [pair_tac, pair_tac],
    Cases_on `load` >| [multi_tac, multi_tac],
    Cases_on `load` >| [lane_tac, lane_tac]
  ]
QED

Theorem asl_mem_sim:
  asl_mem_instr i ⇒ asl_sim i
Proof
  metis_tac[asl_mem_sim_both, asl_sim_both_def]
QED

Theorem asl_mem_sim_full:
  asl_mem_instr i ⇒ asl_sim_full i
Proof
  metis_tac[asl_mem_sim_both, asl_sim_both_def]
QED
