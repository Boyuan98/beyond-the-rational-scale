#!/usr/bin/env bash
# Checked under Linux with the pinned Lean 4.36.0 distribution and zstd.
# Run after bash reproduce.sh. This script makes a temporary compressed export.
set -euo pipefail
cd "$(dirname "$0")"
out="verification"
mkdir -p "$out"
test -f .lake/build/lib/lean/Audit/OrdinaryHosts.olean
test -f .lake/build/lib/lean/Audit/IrrationalFamily.olean
test -f .lake/build/lib/lean/Consequences.olean || { echo "Run bash ratios.sh first." >&2; exit 1; }
if ! command -v nanoda_bin >/dev/null; then
  export PATH="$(lean --print-prefix)/bin:$PATH"
fi
for tool in leanexport leanchecker nanoda_bin zstd; do command -v "$tool" >/dev/null; done
dir=$(mktemp -d)
trap 'rm -f "$dir/proof.zst"; rmdir "$dir"' EXIT
file="$dir/proof.zst"
if [ "${1:-}" = "--keep" ]; then
  test ! -e "certificate.jsonl.zst"
  file="certificate.jsonl.zst"
elif [ "$#" -ne 0 ]; then
  echo "Usage: bash independent.sh [--keep]" >&2
  exit 2
fi
{
  lean --version
  zstd --version
  sha256sum "$(command -v leanexport)" "$(command -v nanoda_bin)" "$(command -v leanchecker)" | awk '{n=split($2,a,"/"); print $1,a[n]}'
  echo 'Exporting the declared roots to a closed Lean proof stream.'
  lake env leanexport Audit.OrdinaryHosts Audit.IrrationalFamily Consequences -- Turaudit.Result.theorem_1_1 Turaudit.Result.one_graph Turaudit.Result.ordinary_hosts Turaudit.Result.OrdinaryProblem Turaudit.Result.limit_explicit Turaudit.Result.arbitrarily_close Turaudit.Result.same_graph_limits | zstd -q -1 -T1 -o "$file"
  echo 'SHA-256 of the uncompressed export'
  zstd -dc "$file" | sha256sum
  echo 'Nanoda configuration'
  cat nanoda.json
  zstd -dc "$file" | RAYON_NUM_THREADS=2 nanoda_bin nanoda.json
} 2>&1 | tee "$out/independent.log"
grep -Fq "theorem Turaudit.Result.theorem_1_1" "$out/independent.log"
grep -Fq "theorem Turaudit.Result.one_graph" "$out/independent.log"
grep -Fq "theorem Turaudit.Result.ordinary_hosts" "$out/independent.log"
grep -Fq "theorem Turaudit.Result.limit_explicit" "$out/independent.log"
grep -Fq "theorem Turaudit.Result.arbitrarily_close" "$out/independent.log"
grep -Fq "theorem Turaudit.Result.same_graph_limits" "$out/independent.log"
grep -Eq '^Checked [0-9]+ declarations with no errors' "$out/independent.log"
{
  echo 'Replaying the identical proof stream in a fresh Lean kernel'
  zstd -dc "$file" | leanchecker --from-export /dev/stdin
} 2>&1 | tee "$out/kernel.log"
grep -Fq 'Lean default kernel accepts the solution' "$out/kernel.log"
