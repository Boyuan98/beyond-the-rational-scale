#!/usr/bin/env bash
# Run from this supplement after the matching v31 source tree has been built.
set -euo pipefail
[[ "$#" -eq 2 ]] || { echo "Usage: bash build-fibres.sh /path/to/built/v31 /new/output/directory"; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
src=$(cd "$1" && pwd)
test -f "$src/.lake/build/lib/lean/Audit/StepSurvey.olean"
test ! -e "$2"
mkdir -p "$2"
out=$(cd "$2" && pwd)
cd "$src"
export LEAN_NUM_THREADS=2
export LEAN_ABORT_ON_PANIC=1
unset LEAN_PATH
bin=$(lean --print-prefix)/bin
export PATH="$bin:$PATH"
version=$(lean --version)
echo "$version"
[[ "$version" == *"4.36.0,"*"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"* ]]
LIBPATH=$(lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$LIBPATH"
lean --root="$here" -o "$out/FibreReadout.olean" "$here/FibreReadout.lean"
lean --root="$here" "$here/FibreCheck.lean" > "$out/statements.log" 2>&1
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$out/statements.log")" = 14
if grep -Eq 'error:|warning:|sorryAx|failed to pretty print|admitAx' "$out/statements.log"; then exit 1; fi
echo "All 14 named supplement theorems have the expected axiom report."
leanexport FibreReadout -- Turaudit.Review.same_key Turaudit.Review.fixed_image Turaudit.Review.fixed_product Turaudit.Review.dyadic Turaudit.Review.fixed_bounds Turaudit.Review.whole_preserves Turaudit.Review.coarser_preserves Turaudit.Review.retained_upper Turaudit.Review.retained_diagonal Turaudit.Review.diagonal_example Turaudit.Review.cuts Turaudit.Review.certify Turaudit.Review.clash Turaudit.Review.off_diagonal_example | zstd -q -1 -T1 -o "$out/fibres.jsonl.zst"
echo "Uncompressed SHA-256"
zstd -dc "$out/fibres.jsonl.zst" | sha256sum
sha256sum "$here/FibreReadout.lean" "$here/FibreCheck.lean" "$out/fibres.jsonl.zst" | awk '{n=split($2,a,"/");print $1,a[n]}'
