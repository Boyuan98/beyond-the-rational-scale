#!/usr/bin/env bash
# Linux x86_64, official Lean 4.36.0 and zstd. No project cache or network.
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH
export LEAN_ABORT_ON_PANIC=1 LEAN_NUM_THREADS=2 RAYON_NUM_THREADS=2
ulimit -c 0
sha256sum --check --quiet SHA256SUMS
bin="$(lean --print-prefix)/bin"
export PATH="$bin:$PATH"
version=$("$bin/lean" --version)
echo "$version"
[[ "$version" == *"4.36.0,"*"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"* ]] || { echo "Expected official Lean 4.36.0" >&2; exit 1; }
proof=fibres.jsonl.zst
digest=$(zstd -dc "$proof" | sha256sum | awk '{print $1}')
echo "Raw export digest $digest"
test "$digest" = 647d2b0694ad7eb9b9df070457e216ac1a6eda25e616bddb25f1298948141284
work=$(mktemp -d)
trap 'rm -f "$work"/{nanoda,kernel}.log; rmdir "$work"' EXIT
echo "1/2  Checking all 14 theorems and their dependencies in Nanoda"
zstd -dc "$proof" | "$bin/nanoda_bin" fibres.json 2>&1 | tee "$work/nanoda.log"
for n in same_key fixed_image fixed_product dyadic fixed_bounds whole_preserves coarser_preserves retained_upper retained_diagonal diagonal_example cuts certify clash off_diagonal_example; do
  grep -Eq "^theorem Turaudit[.]Review[.]$n([.]| )" "$work/nanoda.log"
done
grep -Fq 'Checked 6353 declarations with no errors' "$work/nanoda.log"
echo "2/2  Replaying the same stream in an empty Lean kernel"
zstd -dc "$proof" | "$bin/leanchecker" --from-export /dev/stdin 2>&1 | tee "$work/kernel.log"
grep -Fq 'Lean default kernel accepts the solution' "$work/kernel.log"
echo "PASS   14 additional pairing checks in Nanoda and Lean. Use the separate v31 certificate for the main theorem."
