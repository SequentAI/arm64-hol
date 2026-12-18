# Equivalence with Arm's Armv9.4-A specification

This optional package relates `arm64-hol` to Arm's own Armv9.4-A
specification, exported to HOL4 from the Sail translation of Arm's ASL in
[rems-project/sail-arm](https://github.com/rems-project/sail-arm)
(`arm-v9.4-a`, revision `f7e11ae`). Neither the default build nor CI
builds it: the model takes about 7 hours to build from scratch. Build and
check it by naming its theories:

```bash
holbuild build aslSimTheory aslCompleteTheory aslNonVacuityTheory aslDecodeNonVacuityTheory
proof_scripts=(asl-equiv/proofs/*Script.sml)
proof_theories=("${proof_scripts[@]##*/}")
holbuild check preludeTheory undefined_overrideTheory armv9_typesTheory armv9_p{1..32}Theory \
  "${proof_theories[@]/%Script.sml/Theory}"
```

With a built HOL4 at the pinned revision, the `Holmakefile` in `proofs/`
includes the ISA and the model. The model includes the Sail and Lem
libraries. A downstream build can import the proofs through `proofs/`
using the standard HOL heap.

- `model/` is the generated specification: the A64 instruction set without
  A32, SVE, SME or devices, with flat identity memory (no address
  translation) and each UNKNOWN value a fixed unspecified value (HOL's
  `ARB`), and `ConstrainUnpredictable` making the choices of Arm's
  Armv9.3-A specification. It is split into the theories `armv9_p1` to
  `armv9_p32`; each opens only the earlier parts it uses, so independent
  parts build in parallel. `armv9_p32` holds `DecodeExecute` and has the whole
  model as ancestors: it is the theory to open.
- `lib/` holds the Lem and Sail support libraries the model needs.
- `gen/generate.sh` regenerates `model/`; its header says how.
  `gen/sim_mem.sh` regenerates the memory simulation theories
  (`proofs/aslSimMem*` but `aslSimMem` itself), one per addressing mode
  or structure kind.
- `proofs/` relates the two. `arm64Asl` defines the state relation, the
  system configuration `arm64-hol` assumes (EL0, not in Debug state, and
  so on), the specification's step, and `asl_complete`, the converse of
  the simulation. `asl_complete` takes a related state in
  that configuration with every feature Armv9.4-A requires implemented, an
  aligned PC that `arm64-hol` may execute from, and a successful step of
  the specification; it states that `arm64-hol` decodes the instruction and
  that its step, when it doesn't fault, reaches a related state. So an
  instruction `arm64-hol` lacks can't go unnoticed. `aslComplete` proves
  this property for all immediate data-processing encodings and the
  five unallocated top-level groups. It proves it for register
  data-processing encodings outside the FlagM and pointer-authentication
  dispatch clauses. `asl_scalar_sim_both` proves simulation under both the
  pilot and Armv9.4-A profiles for scalar integer instructions, all modeled
  branches, NOP, the original `FmovW`, `FmovX` and `FmovToD` transfers, and
  the memory forms collected by `aslSimMem`. These include literal,
  immediate, register-offset and pair transfers, PRFM, LD1–LD4 and ST1–ST4
  of multiple structures and of one lane, and LD1R–LD4R, at any address.
  `asl_step_scalar_full` and `asl_step_cv_scalar_full` give the full-profile
  step results. `asl_complete_word_scalar` gives reverse completeness for
  words that decode to an `asl_scalar` instruction. The configuration fixes
  the vector lengths at 128 bits (no wider SME or SVE), which is what `arm64-hol`'s
  128-bit vector registers model. Not covered: a general-register single
  or pair transfer that writes back to a base register it also transfers
  is CONSTRAINED UNPREDICTABLE, and the specification executes it (a load
  without the write-back, a store with the register's value), but
  `arm64-hol` rejects it, so it is a known gap in `arm64-hol`'s coverage.
  A pair load whose two destinations are the same register is CONSTRAINED
  UNPREDICTABLE too, but the specification makes it undefined, matching
  `arm64-hol`'s rejection.
  Evaluating one instruction in the specification is split into proof
  steps, each bounded by a count of evaluation rounds and decided guards
  rather than by time, so it stays within holbuild's per-step limit.
  `aslNonVacuity` and `aslDecodeNonVacuity` show that the hypotheses hold
  for some states, in both feature configurations.

`aslSimSimdData` collects the forward simulations for AdvSIMD modified
immediates, permutes, table lookups, extracts, across-lane reductions,
copies, three-register operations on lanes of different widths, shifts by
an immediate, two-register miscellaneous operations, and three-register
operations on lanes of the same width. `asl_simd_data_sim_both` covers
every valid encoding of these constructors, including both choices of
`ConstrainUnpredictableBool` at vector writes. `aslSim` lifts the result to
`step` and `step_cv` under both `arm64_asl_ok` and `arm64_asl_full`. Its
`asl_complete_word_simd_data` applies to words whose `armv9_4` decode
selects one of these constructors.

`aslSimSimdCopy` proves scalar DUP, vector DUP from an element or a
general register, INS from an element or a general register, SMOV and
UMOV. These proofs use the corrected `unsigned_subrange` from
[#33](https://github.com/SequentAI/arm64-hol/pull/33), which restores
lane 1 for `DUP B0, V1.B[1]` (`0x5e030420`).

`aslSimSimdThreeDifferent` covers widening add and subtract, high-half
narrowing add and subtract with and without rounding, widening absolute
difference and multiply with their accumulate forms, scalar and vector
saturating doubling multiply, and byte and 64-bit PMULL and PMULL2.
The saturation proof accounts for ASL's sticky FPSR.QC updates, which
preserve the state relation and both profiles.

`asl_sim_simd_shift_imm` covers all 13 valid AdvSIMD shift-by-immediate
opcode codes, including scalar and vector shifts, rounded accumulation,
insertion, saturation, narrowing and widening. Narrowing into the high
half preserves the low half of the destination. Saturating shifts share
the sticky FPSR.QC update proof.

`asl_sim_simd_two_misc` covers every valid scalar and vector encoding of
AdvSIMD's two-register miscellaneous integer group. This includes reversals,
pairwise widening adds and their accumulate forms, saturation, counts,
comparisons against zero, narrowing, widening shift, and unsigned reciprocal
and reciprocal square-root estimates. For `URSQRTE`, a bounded-search lemma
relates the ISA's executable search to the pure ASL loop. No profile change
is needed.

`asl_sim_simd_three_same` covers all 24 integer opcode codes for
same-width scalar and vector operations, including halving add and
subtract, bitwise operations, comparisons, pairwise add and min/max,
register shifts, PMUL, and saturating doubling multiply-high. The register-shift
proof uses the signed low byte of each shift operand symbolically.
The saturation proofs account for the sticky FPSR.QC updates.

`asl_sim_simd_three_extension` covers the scalar and vector rounding
doubling multiply-accumulate forms, signed, unsigned and mixed byte dot
products, and signed, unsigned and mixed integer matrix multiply.
The RDM proof accounts for sticky FPSR.QC, and the vector write proof
covers either allowed upper-bit zeroing outcome. These instructions use
the full Armv9.4-A profile. In `aslSim`, `asl_simd_ext_instr` connects
them to `asl_step_simd_ext_full`, `asl_step_cv_simd_ext_full`, and
`asl_complete_word_simd_ext`.

`asl_sim_simd_by_element` covers the indexed-element forms of wrapping,
widening and saturating multiply, rounding doubling multiply-accumulate,
and signed, unsigned and mixed byte dot products. The base forms also
hold under both profiles by `asl_sim_simd_by_element_base`. The proofs
cover either upper-bit zeroing outcome and the sticky FPSR.QC updates
of saturating forms.

`asl_sim_simd_transfer_both` covers all six FMOV transfers between scalar
vector lanes and general registers under both profiles.

Under `arm64_asl_full`, the scalar binary64 proofs cover FMOV, FABS, FNEG,
FSQRT, FADD, FSUB, FMUL, FDIV, FCMP and FCMPE (register and zero), SCVTF
and UCVTF (32-bit and 64-bit input), and FCVTNS (32-bit and 64-bit output).
The state relation compares the implemented FPCR bits (`0x07FFBF07`)
and the six scalar sticky FPSR bits (`0x9F`). Full-profile simulation
requires the implemented FPCR bits to be zero. This admits the default
round-to-nearest, ties-to-even mode with exception traps disabled.
`state_rel_exists` holds for any ISA state, and `state_rel_exists_full`
takes the same FPCR condition on the ISA state.

The generator corrects Sail 0.17.1's swapped real greater-than and
less-than-or-equal mappings for the HOL4 export. The correction affects
34 comparison sites in five generated theories.

`asl_sim_all_full` proves forward simulation for every `arm64_instr`
constructor under `arm64_asl_full`. On a successful model step,
`asl_step_full` and `asl_step_cv_full` give the corresponding successful
ASL step and preserve the state relation and full profile.
`asl_complete_word_decoded` proves word completeness for every encoding
that `decode armv9_4` accepts. `asl_complete_outside_pending` also covers
all words outside `asl_pending`, the bit mask formed from the DataProcReg,
BranchExcSys, LoadStore and FPSIMD pending predicates. DataProcImm and
the five unallocated groups contribute no pending words.
`asl_pending_unmodeled` proves that every pending word is rejected by
`decode armv9_4`.

The mask includes families whose behavior remains outside the model.
Some inherited branch and system masks also include subencodings that
cannot complete at EL0. The MOPS witnesses have the explicit
arbitrary-value hypotheses described below.

## Branches, exceptions and system instructions

`asl_complete_branch_exc_sys` covers the `DecodeA64_BranchExcSys` group
(bits 28:26 equal to 5) outside `asl_branch_exc_sys_pending`. The proof
splits all 69 decoder clauses. It uses full-profile simulation for
B, BL, B.cond, CBZ, CBNZ, TBZ, TBNZ, BR, BLR, RET and NOP.
It proves that fallthrough, the TME and D128 forms, exception and debug
returns, DCPS1–3, HVC, SMC, SVC, BRK and HLT cannot complete successfully
under the EL0 step wrapper. The exception-entry proof tracks the target
EL. The HLT proof tracks debug halt status, including when halting is
enabled. GCSB, DGH and PSB reach `EndOfInstruction` when their respective
GCS, DGH and SPE features are disabled. The wrapper completes those
steps at EL0.

The pending predicate covers 33 unmodeled decoder clauses with EL0 success:

- Conditional branch and pointer authentication: BC.cond, BRA, BLRA,
  RETA, AUTIA, AUTIB, PACIA, PACIB and XPACLRI.
- Flag operations: AXFLAG, CFINV and XAFLAG.
- Hints and waits: BTI, CHKFEAT, CLRBHB, CSDB, DGH, ESB, GCSB, HINT
  beyond NOP, WFET and WFIT.
- Barriers and exclusive state: CLREX, DMB, DSB, DSB nXS, ISB and SB.
- System instructions: MRS, MSR (register), MSR (immediate), SYS and SYSL.

The generic HINT clause (SEE 104) handles NOP, PSB, SEV, SEVL, TSB, WFE,
WFI and YIELD directly. Its earlier guard makes their dedicated clauses
(SEE 105–112) unreachable on the initial dispatch. The pending HINT mask
includes those seven unmodeled instructions. It excludes NOP, the named
hints that precede guard 104, and the encodings that retry to PACIA,
PACIB or XPACLRI. The `aslCompleteTheory` build checks all 128 HINT
words against the individual masks, requiring zero matches for NOP and
one match in the expected clause for every other word.

The MRS, MSR (register) and SYS masks cover their generated decoder clauses,
including privileged and unallocated subencodings. The MSR (immediate)
mask selects SSBS, DIT, DAIFSet and DAIFClr. The other fields either
raise an exception or produce a `SEE` retry that the decoder rejects
after checking the separately pending XAFLAG encoding.
The SYSL mask selects GCSPOPM and GCSSS2 with arbitrary Rt. Those two
encodings reach `EndOfInstruction` even with GCS disabled, and the step
wrapper accepts that outcome at EL0. The remaining SYSL encodings run
a system-access check that can take a BTI exception. When the check
returns normally, the unallocated system-access handler rejects the
encoding, including on its EL2 trap path.
BRA and BLRA require either a register modifier or the encoded zero
modifier with Rm equal to 31.

`asl_branch_exc_sys_witnesses` proves successful fetch and step from an
aligned, related full-profile state for 41 words. They cover all 33
pending clauses, including eight words handled by the generic HINT
clause and separate witnesses for the two SYSL subencodings.

## Loads and stores

`asl_complete_load_store` covers the `DecodeA64_LoadStore` group (bit 27
set and bit 25 clear) outside the syntactic predicate `asl_load_store_pending`.
The proof follows all 295 ordered decoder clauses. It uses full-profile
simulation for literal loads, immediate and register offsets, pairs, and
multiple-structure and lane transfers. Rejection covers reserved encodings,
disabled features, equal-destination pair loads that select `Constraint_UNDEF`,
and MOPS register overlaps that select `Constraint_UNDEF`. The MOPS proof
also checks the SEE retry that reaches SET or SETG.

The pending masks cover these unmodeled families:

- General-register base overlap on otherwise valid single and pair write-back.
- CAS and CASP, ordinary and limited-ordered acquire/release transfers, and
  single and pair exclusives.
- LSE arithmetic and logical read-modify-write, SWP, LDAPR, and pointer
  authentication loads LDRAA and LDRAB.
- GPR and SIMD LDAPUR/STLUR, LDAPR/STLR with write-back, LDIAPP/STILP, and
  the AdvSIMD LDAP1/STL1 forms.
- CPY, CPYF and SET.

HOL4 checks unconditional, aligned EL0 fetch-to-`Value ()` witnesses for 40
words covering the non-MOPS masks. The nine MOPS examples cover the prologue,
main and epilogue for CPY, CPYF and SET. These examples assume
`(ARB : word64) = 0w` and `(ARB : bool) = F` because the exported model uses fixed
arbitrary values for the MOPS stage-size and parameter-check stubs. The
prologue obstruction shows that the minimum signed 64-bit choice cannot pass
the stage-size assertions for an architectural clamped count. The reverse
completeness theorem itself has no `ARB` assumptions.

## Floating point and AdvSIMD, bit 21 set

`asl_complete_fpsimd_b21` covers 325 clauses in `DecodeA64_DataProcFPSIMD`.
The domain has bits 27:25 equal to 7, bits 31 and 24 clear, bit 21 set,
and bit 30 set whenever bit 28 is set. The proof uses full-profile
simulation for 75 same-width three-register integer clauses, 29
mixed-width three-register clauses, 44 two-register miscellaneous
clauses, 8 across-lane clauses, 4 AES clauses and 3 SHA clauses. It proves
rejection for unallocated encodings and for the four FHM clauses because
`arm64_asl_full` disables `FEAT_FHM`.

The syntactic `asl_fpsimd_b21_pending` mask covers 33 same-width FP
clauses, 57 two-register FP clauses, 9 pairwise and across-lane FP
clauses, 58 FP16 clauses and one BF16 clause. The masks include the
layout restrictions on vector size, scalar pairwise FP16, across-lane
FP extrema and `FCVTXN`. `aslCompleteFpsimd*NonVacuity*` provides one
unconditional aligned EL0 fetch-to-`Value ()` witness for each of the 158
pending clauses. The proofs use zero vector registers for most examples
and quiet NaNs for reciprocal and reciprocal square-root step
instructions. Both outcomes of the upper-vector-bit write choice are
covered.

`lib/` is Lem's and Sail's HOL4 output as they ship it, except for the
pure loops `while` and `until` in `sail2_values`: Lem's definitions of
them could never be unfolded, since the termination relation they assume
holds for no relation. They are defined through HOL's `WHILE` instead, and
`sail2_valuesAuxiliary` proves Lem's equations for them (`while_rw`,
`until_rw`). The model's export (`gen/generate.sh`) doesn't regenerate
`lib/sail/sail2_values*`. Lem leaves 32 of
its recursive functions without termination proofs, so their equations
(`_def`) and induction theorems (`_ind`) carry the termination conditions
as hypotheses, and `holbuild check` reports them. About 24 of them recurse
on a list or a number (`foreachM`, `repeat`, …) and could be proved to
terminate; the others are loops that need not terminate (`whileM`,
`untilM`, …). No theorem in `model/` or `proofs/` depends on them; a proof
that evaluates one discharges its conditions where it uses it.


## Remaining floating point and AdvSIMD encodings

`asl_complete_fpsimd_rest` proves reverse completeness for the other
250 dispatch clauses, outside `asl_fpsimd_rest_pending`. The proof uses
full-profile simulation for the six scalar FMOV transfers, modeled
binary64 scalar forms, crypto, modeled vector transfers, integer
by-element operations and shifts.
The immediate decoder proof follows the second dispatch after
`Error_See "asimdimm"`. In particular, FP16 immediate FMOV is reached
after the vector fixed-point conversion decoder declines that word.

The remaining pending masks select unmodeled scalar FP, FP16 and BF16
three-register operations, complex FP, FP by-element operations, and
FP immediate and fixed-point conversions. Their guards include the
allocated type, vector size, element index and immediate ranges.
The witness proofs check aligned EL0 fetch-to-`Value ()` execution
under both choices for writing the upper vector bits.

`asl_complete_fpsimd` combines the two FPSIMD slices and covers the
whole group outside `asl_fpsimd_pending`.

## Licences

`model/` is derived from Arm's specification and is under the
BSD-3-Clause-Clear licence in `model/LICENSE`, as are the generator inputs
taken from or patching sail-arm: `gen/constrain_unpredictable.hol` (the
choice table of sail-arm's Armv9.3-A specification) and
`gen/sail/flat_memory.*`. `lib/lem` and `lib/sail` are under the Lem and
Sail licences in their directories; `gen/lem-lib/` and
`gen/sail/undefined_override.lem` are adapted from Sail's libraries and are
under the Sail licence in `lib/sail/LICENSE`. The rest of this package is
under the repository's licence.
