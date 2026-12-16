#!/usr/bin/env bash
# Only an inspection index. This script is separate from elaborating the proof.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p verification
dir=$(mktemp -d)
trap 'rm -f "$dir/refs.jsonl"; rmdir "$dir"' EXIT
lake env lean --run TraceProof.lean "$dir/refs.jsonl"
python3 paths.py "$dir/refs.jsonl" . | tee verification/paths.log
