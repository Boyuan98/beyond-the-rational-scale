#!/usr/bin/env bash
# Build ONLY the mathlib formulation. No project module is on LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
if [ "$#" -ne 1 ]; then
  echo "Usage: bash reference.sh OUTPUT.jsonl.zst" >&2
  exit 2
fi
dest="$1"
test ! -e "$dest"
bin=$(lean --print-prefix)/bin
export PATH="$bin:$PATH"
test -d .lake/packages/mathlib/.lake/build/lib/lean
tmp=$(mktemp -d)
trap 'rm -f "$tmp"/Reference.* "$tmp"/ReferenceNotation.*; rmdir "$tmp"' EXIT
export LEAN_PATH="$tmp"
for path in .lake/packages/*/.lake/build/lib/lean; do
  case "$path" in *LeanArchitect*) continue;; esac
  if [ -d "$path" ]; then LEAN_PATH="$LEAN_PATH:$PWD/$path"; fi
done
lean -o "$tmp/ReferenceNotation.olean" ReferenceNotation.lean
lean -o "$tmp/Reference.olean" Reference.lean
lean CheckPresentation.lean
leanexport Reference -- Turaudit.Result.GoalMain Turaudit.Result.GoalOne Turaudit.Result.GoalHosts Turaudit.Result.GoalLimit Turaudit.Result.GoalFamily Turaudit.Result.GoalRatios propext Classical.choice Quot.sound | zstd -q -1 -T1 -o "$dest"
echo "SHA-256 of the uncompressed, separately elaborated reference"
zstd -dc "$dest" | sha256sum
