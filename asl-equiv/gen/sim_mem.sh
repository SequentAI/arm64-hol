#!/bin/bash
# Regenerates every generated memory simulation theory. Run from the repository root.
set -e
G=$(dirname "$0"); P=asl-equiv/proofs
gen() { out=$1; shift; python3 "$@" | sed '/^ \+$/d' > $P/${out}Script.sml.new && mv $P/${out}Script.sml.new $P/${out}Script.sml; }
gen aslSimMemImmScaled $G/sim_mem.py aslSimMemImmScaled Scaled scaled ", unsigned and scaled"
gen aslSimMemImmOffset $G/sim_mem.py aslSimMemImmOffset "Unscaled Offset" offset ", unscaled"
gen aslSimMemImmPre $G/sim_mem.py aslSimMemImmPre "Unscaled PreIndex" pre ", pre-indexed"
gen aslSimMemImmPost $G/sim_mem.py aslSimMemImmPost "Unscaled PostIndex" post ", post-indexed"
gen aslSimMemImmUnpriv $G/sim_mem.py aslSimMemImmUnpriv "Unscaled Unprivileged" unpriv ", unprivileged"
for e in 2 3 6 7; do gen aslSimMemRegExt$e $G/sim_mem.py reg aslSimMemRegExt$e $e ""; done
gen aslSimMemLiteral $G/sim_mem.py lit aslSimMemLiteral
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
gen aslSimMemSimdPairOffset $G/sim_mem_pair.py "simd" "aslSimMemSimdPairOffset" "Offset" "offset" ", signed offset"
gen aslSimMemSimdPairPre $G/sim_mem_pair.py "simd" "aslSimMemSimdPairPre" "PreIndex" "pre" ", pre-indexed"
gen aslSimMemSimdPairPost $G/sim_mem_pair.py "simd" "aslSimMemSimdPairPost" "PostIndex" "post" ", post-indexed"
gen aslSimMemSimdPairNonTemporal $G/sim_mem_pair.py "simd" "aslSimMemSimdPairNonTemporal" "NonTemporal" "nontemporal" ", non-temporal"
