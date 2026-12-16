#!/usr/bin/env bash
# Each argument names a zstd-compressed leanexport JSONL stream.
set -euo pipefail
cd "$(dirname "$0")"
reference="${1:-reference.jsonl.zst}"
proof="${2:-certificate.jsonl.zst}"
test -f "$reference" && test -f "$proof"
zstd -tq "$reference" "$proof"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
# Neither project oleans nor mathlib are needed by this program.
unset LEAN_PATH
lean --run Compare.lean <(zstd -dc "$reference") <(zstd -dc "$proof")
