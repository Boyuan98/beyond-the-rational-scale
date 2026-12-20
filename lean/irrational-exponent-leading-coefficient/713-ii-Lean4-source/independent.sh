#!/usr/bin/env bash
# After building Exact.Ordinary. Use a new directory or a fresh target path.
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$(lean --print-prefix)/bin:$PATH"
out="verification"
mkdir -p "$out"
for tool in leanexport leanchecker nanoda_bin zstd; do command -v "$tool" >/dev/null; done
file="${1:-certificate.jsonl.zst}"
test ! -e "$file"
test -f .lake/build/lib/lean/Exact/Ordinary.olean
{
  lean --version
  zstd --version
  sha256sum "$(command -v leanexport)" "$(command -v nanoda_bin)" "$(command -v leanchecker)" | awk '{n=split($2,a,"/");print $1,a[n]}'
  echo 'Exporting the four theorem roots and their full transitive dependencies.'
  lake env leanexport Exact.Ordinary -- Turaudit.Exact.not_erdos_713_ii Turaudit.Exact.one Turaudit.Exact.all_large Turaudit.Exact.ordinary | zstd -q -1 -T1 -o "$file"
  zstd -tq "$file"
  echo 'SHA-256 of the uncompressed export'
  zstd -dc "$file" | sha256sum
  echo 'Nanoda configuration'
  cat nanoda.json
  zstd -dc "$file" | RAYON_NUM_THREADS=2 nanoda_bin nanoda.json
} 2>&1 | tee "$out/independent.log"
grep -Fq "theorem Turaudit.Exact.not_erdos_713_ii" "$out/independent.log"
grep -Fq "theorem Turaudit.Exact.one" "$out/independent.log"
grep -Fq "theorem Turaudit.Exact.all_large" "$out/independent.log"
grep -Fq "theorem Turaudit.Exact.ordinary" "$out/independent.log"
grep -Eq '^Checked [0-9]+ declarations with no errors' "$out/independent.log"
{
  echo 'Replaying the same proof terms in a fresh Lean kernel.'
  zstd -dc "$file" | leanchecker --from-export /dev/stdin
} 2>&1 | tee "$out/kernel.log"
grep -Fq 'Lean default kernel accepts the solution' "$out/kernel.log"
