#!/usr/bin/env bash
# Adapt Lem's HOL4 output to the HOL4 revision this project pins, and give
# the specification's stubbed ConstrainUnpredictable Arm's choices.
set -euo pipefail
# sail-arm's arm-v9.4-a stubs ConstrainUnpredictable as UNKNOWN (stubs.sail);
# constrain_unpredictable.hol is the choice table of arm-v9.3-a's
# v8_base.sail, the Arm pseudocode's, with UNKNOWN for every other case.
export CU_DEF=$(dirname "$(realpath "$0")")/constrain_unpredictable.hol
export PATCH_COUNTS=$(mktemp)
trap 'rm -f "$PATCH_COUNTS"' EXIT
for f in "$@"; do
  perl -0777 -i -pe '
    BEGIN { local $/; open my $h, "<", $ENV{CU_DEF} or die; $cu = <$h>; chomp $cu }
    # computeLib.auto_import_definitions is a HOLFlags.bflag, not a ref.
    s/Lib\.with_flag \(computeLib\.auto_import_definitions, false\)/HOLFlags.with_bflags [(computeLib.auto_import_definitions, false)]/g;
    # relationTheory.tc was renamed transitive_closure.
    s/\(tc \(/(transitive_closure (/g; s/\(tc r\)/(transitive_closure r)/g;
    # whileTheory was renamed WhileTheory.
    s/\bwhileTheory\./WhileTheory./g;
    $constraints += s/^ \(\(ConstrainUnpredictable:Unpredictable ->.* which=  \(UNKNOWN_Constraint \(\) \)\)`;$/$cu/gm;
    # Backport Sail 1f8f173f for the pinned Sail 0.17.1.
    $subranges += s/^( \(\(unsigned_subrange:.* xs i j=\n    \(let xs =\n     \(\(shiftr\n        \(\(and_vec xs\n            \(\(slice_mask .*\n           :  .*\)\) )i$/${1}j/gm;
    END {
      open my $o, ">>", $ENV{PATCH_COUNTS} or die;
      print $o $constraints + 0, " ", $subranges + 0, "\n"
    }
  ' "$f"
done
read -r constraints subranges < <(
  awk '{ constraints += $1; subranges += $2 } END { print constraints + 0, subranges + 0 }' "$PATCH_COUNTS"
)
if [ "$constraints" != 1 ]; then
  echo "fix-hol.sh: replaced ConstrainUnpredictable $constraints times, expected 1" >&2
  exit 1
fi
if [ "$subranges" != 1 ]; then
  echo "fix-hol.sh: replaced unsigned_subrange $subranges times, expected 1" >&2
  exit 1
fi
