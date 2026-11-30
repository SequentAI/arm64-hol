#!/bin/bash
# Regenerates every generated memory simulation theory. Run from the repository root.
set -eo pipefail
G=$(dirname "$0"); P=asl-equiv/proofs
gen() { out=$1; shift; python3 "$@" | sed '/^ \+$/d' > $P/${out}Script.sml.new && mv $P/${out}Script.sml.new $P/${out}Script.sml; }
gen aslSimMemImmScaled $G/sim_mem.py aslSimMemImmScaled Scaled scaled ", unsigned and scaled"
gen aslSimMemImmOffset $G/sim_mem.py aslSimMemImmOffset "Unscaled Offset" offset ", unscaled"
gen aslSimMemImmPre $G/sim_mem.py aslSimMemImmPre "Unscaled PreIndex" pre ", pre-indexed"
gen aslSimMemImmPost $G/sim_mem.py aslSimMemImmPost "Unscaled PostIndex" post ", post-indexed"
gen aslSimMemImmUnpriv $G/sim_mem.py aslSimMemImmUnpriv "Unscaled Unprivileged" unpriv ", unprivileged"
for e in 2 3 6 7; do gen aslSimMemRegExt$e $G/sim_mem.py reg aslSimMemRegExt$e $e ""; done
gen aslSimMemLiteral $G/sim_mem.py lit aslSimMemLiteral
gen aslSimMemSimdLiteral $G/sim_mem.py simd_lit aslSimMemSimdLiteral
gen aslSimMemPairOffset $G/sim_mem_pair.py aslSimMemPairOffset Offset offset ", signed offset"
gen aslSimMemPairPre $G/sim_mem_pair.py aslSimMemPairPre PreIndex pre ", pre-indexed"
gen aslSimMemPairPost $G/sim_mem_pair.py aslSimMemPairPost PostIndex post ", post-indexed"
gen aslSimMemPairNonTemporal $G/sim_mem_pair.py aslSimMemPairNonTemporal NonTemporal nontemporal ", non-temporal"
gen aslSimMemSimdScaled $G/sim_mem.py simd aslSimMemSimdScaled "Scaled" scaled ", unsigned and scaled"
gen aslSimMemSimdOffset $G/sim_mem.py simd aslSimMemSimdOffset "Unscaled Offset" offset ", unscaled"
gen aslSimMemSimdPre $G/sim_mem.py simd aslSimMemSimdPre "Unscaled PreIndex" pre ", pre-indexed"
gen aslSimMemSimdPost $G/sim_mem.py simd aslSimMemSimdPost "Unscaled PostIndex" post ", post-indexed"
gen aslSimMemSimdRegExt2 $G/sim_mem.py "simd_reg" "aslSimMemSimdRegExt2" "2" ""
gen aslSimMemSimdRegExt3 $G/sim_mem.py "simd_reg" "aslSimMemSimdRegExt3" "3" ""
gen aslSimMemSimdRegExt6 $G/sim_mem.py "simd_reg" "aslSimMemSimdRegExt6" "6" ""
gen aslSimMemSimdRegExt7 $G/sim_mem.py "simd_reg" "aslSimMemSimdRegExt7" "7" ""
gen aslSimMemSimdLoadScaled $G/sim_mem.py simd_load aslSimMemSimdLoadScaled "Scaled" scaled ", unsigned and scaled"
gen aslSimMemSimdLoadOffset $G/sim_mem.py simd_load aslSimMemSimdLoadOffset "Unscaled Offset" offset ", unscaled"
gen aslSimMemSimdLoadPre $G/sim_mem.py simd_load aslSimMemSimdLoadPre "Unscaled PreIndex" pre ", pre-indexed"
gen aslSimMemSimdLoadPost $G/sim_mem.py simd_load aslSimMemSimdLoadPost "Unscaled PostIndex" post ", post-indexed"
for e in 2 3 6 7; do gen aslSimMemSimdLoadRegExt$e $G/sim_mem.py simd_reg_load aslSimMemSimdLoadRegExt$e $e ""; done
gen aslSimMemSimdPairOffset $G/sim_mem_pair.py "simd" "aslSimMemSimdPairOffset" "Offset" "offset" ", signed offset"
gen aslSimMemSimdPairPre $G/sim_mem_pair.py "simd" "aslSimMemSimdPairPre" "PreIndex" "pre" ", pre-indexed"
gen aslSimMemSimdPairPost $G/sim_mem_pair.py "simd" "aslSimMemSimdPairPost" "PostIndex" "post" ", post-indexed"
gen aslSimMemSimdPairNonTemporal $G/sim_mem_pair.py "simd" "aslSimMemSimdPairNonTemporal" "NonTemporal" "nontemporal" ", non-temporal"
gen aslSimMemSimdPairLoadOffset $G/sim_mem_pair.py simd_load aslSimMemSimdPairLoadOffset Offset offset ", signed offset"
gen aslSimMemSimdPairLoadPre $G/sim_mem_pair.py simd_load aslSimMemSimdPairLoadPre PreIndex pre ", pre-indexed"
gen aslSimMemSimdPairLoadPost $G/sim_mem_pair.py simd_load aslSimMemSimdPairLoadPost PostIndex post ", post-indexed"
gen aslSimMemSimdPairLoadNonTemporal $G/sim_mem_pair.py simd_load aslSimMemSimdPairLoadNonTemporal NonTemporal nontemporal ", non-temporal"
gen aslSimMemMultiSt4 $G/sim_mem_struct.py multi aslSimMemMultiSt4 0 st4 " of four-element structures (ST4)"
gen aslSimMemMultiSt3 $G/sim_mem_struct.py multi aslSimMemMultiSt3 4 st3 " of three-element structures (ST3)"
gen aslSimMemMultiSt2 $G/sim_mem_struct.py multi aslSimMemMultiSt2 8 st2 " of two-element structures (ST2)"
gen aslSimMemMultiSt1 $G/sim_mem_struct.py multi aslSimMemMultiSt1 7 st1 " of one register (ST1)"
gen aslSimMemMultiSt1x2 $G/sim_mem_struct.py multi aslSimMemMultiSt1x2 10 st1x2 " of two registers (ST1)"
gen aslSimMemMultiSt1x3 $G/sim_mem_struct.py multi aslSimMemMultiSt1x3 6 st1x3 " of three registers (ST1)"
gen aslSimMemMultiSt1x4 $G/sim_mem_struct.py multi aslSimMemMultiSt1x4 2 st1x4 " of four registers (ST1)"
for z in 0:B 1:H 2:S 3:D; do s=${z%:*} w=${z#*:}
  gen aslSimMemMultiLd4$w $G/sim_mem_struct.py multi_load aslSimMemMultiLd4$w 0 $s ld4 " of four-element structures (LD4)"
  gen aslSimMemMultiLd3$w $G/sim_mem_struct.py multi_load aslSimMemMultiLd3$w 4 $s ld3 " of three-element structures (LD3)"
  gen aslSimMemMultiLd2$w $G/sim_mem_struct.py multi_load aslSimMemMultiLd2$w 8 $s ld2 " of two-element structures (LD2)"
  gen aslSimMemMultiLd1$w $G/sim_mem_struct.py multi_load aslSimMemMultiLd1$w 7 $s ld1 " of one register (LD1)"
  gen aslSimMemMultiLd1x2$w $G/sim_mem_struct.py multi_load aslSimMemMultiLd1x2$w 10 $s ld1x2 " of two registers (LD1)"
  gen aslSimMemMultiLd1x3$w $G/sim_mem_struct.py multi_load aslSimMemMultiLd1x3$w 6 $s ld1x3 " of three registers (LD1)"
  gen aslSimMemMultiLd1x4$w $G/sim_mem_struct.py multi_load aslSimMemMultiLd1x4$w 2 $s ld1x4 " of four registers (LD1)"
done
gen aslSimMemLaneB $G/sim_mem_struct.py lane aslSimMemLaneB 0 "8-bit"
gen aslSimMemLaneH $G/sim_mem_struct.py lane aslSimMemLaneH 1 "16-bit"
gen aslSimMemLaneS $G/sim_mem_struct.py lane aslSimMemLaneS 2 "32- and 64-bit"
for k in 1 2 3 4; do
  gen aslSimMemLaneLdB$k $G/sim_mem_struct.py lane_load aslSimMemLaneLdB$k 0 $k "LD$k of 8-bit elements"
  gen aslSimMemLaneLdH$k $G/sim_mem_struct.py lane_load aslSimMemLaneLdH$k 1 $k "LD$k of 16-bit elements"
  gen aslSimMemLaneLdS$k $G/sim_mem_struct.py lane_load aslSimMemLaneLdS$k 2 $k "LD$k of 32- and 64-bit elements"
  gen aslSimMemLaneLdR$k $G/sim_mem_struct.py lane_load aslSimMemLaneLdR$k 3 $k "LD${k}R, replicating one element"
done
