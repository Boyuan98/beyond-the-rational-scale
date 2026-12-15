#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build
dest=$(mktemp)
trap 'rm -f "$dest"' EXIT
lake env lean Dependencies.lean > "$dest"
python3 dependencies.py --graph "$dest"
# Declaration order can change between builds. Compare the graphs as sets.
python3 - "$dest" <<'PY'
import pathlib,sys
def read(file):
    rows = {}
    for line in pathlib.Path(file).read_text(encoding='utf8').splitlines():
        mod,n,local,ext = line.split('\t')
        rows[n]=(mod,set(local.split()),set(ext.split()))
    return rows
cur=read(sys.argv[1])
old=read('logs/dependencies.tsv')
if cur!=old:
    print('The declaration graph changed. Compare generated auxiliary names and the Lean version.')
    sys.exit(1)
print('SUPPLIED GRAPH MATCHES')
PY
