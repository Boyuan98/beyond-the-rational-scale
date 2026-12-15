#!/usr/bin/env python3
"""Query the supplied declaration graph. No third-party Python libraries needed."""
from pathlib import Path
import argparse
import collections
import sys

project = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('root', nargs='?', help='declaration to follow, e.g. KWZ.theorem_1_2')
parser.add_argument('--path', help='a local dependency to reach from root')
parser.add_argument('--graph', type=Path, default=project/'logs/dependencies.tsv')
parser.add_argument('--local', action='store_true', help='list reachable project declarations')
parser.add_argument('--mathlib', action='store_true', help='list direct mathlib references in the local closure')
parser.add_argument('--modules', action='store_true', help='list reachable project modules')
args = parser.parse_args()
nodes = {}
for line in args.graph.read_text(encoding='utf-8').splitlines():
    mod, name, local, mathlib = line.split('\t')
    if name in nodes:
        sys.exit(f'duplicate name {name}')
    nodes[name] = (mod, set(local.split()), set(mathlib.split()))
unknown = {v for _, refs, _ in nodes.values() for v in refs if v not in nodes}
if unknown:
    sys.exit(f'unresolved local references {unknown}')

def paths(start):
    if start not in nodes:
        sys.exit(f'unknown root {start}')
    prev = {start: None}
    queue = collections.deque([start])
    while queue:
        u = queue.popleft()
        for v in sorted(nodes[u][1]):
            if v not in prev:
                queue.append(v)
                prev[v] = u
    return prev

checks = {
  'KWZ.direct_uniform': (['KWZ.Short.rare','KWZ.Stability.mean_association',
       'KWZ.Stability.PartialTable.total_reverse','KWZ.Stability.select_rows'],
       ['KWZ.Stability.sample_recovery','KWZ.Two.lower_limit']),
  'KWZ.Family.direct_goal': (['KWZ.Family.direct_numeric'], ['KWZ.Stability.sample_recovery','KWZ.Two.lower_limit']),
  'KWZ.Thin.gap_iff_no_peak': (['KWZ.Thin.realized_iff','KWZ.Thin.cap_window'], ['KWZ.Stability.sample_recovery']),
  'KWZ.uniform_ternary': (['KWZ.Stability.ternary_of_rows','KWZ.Short.rare'], ['KWZ.Stability.sample_recovery']),
  'KWZ.exists_bipartite_oscillation': (
       ['KWZ.Fixed.no_obstruction', 'KWZ.Fixed.gap_numeric', 'KWZ.Stability.sample_recovery',
        'KWZ.Extract.Near.disagree','KWZ.Codegree.Grid.errors','KWZ.Fixed.field_free'],
       ['KWZ.Short.rare','KWZ.Two.lower_limit','KWZ.Extract.Big.global_upper','KWZ.Fixed.peak_iff']),
  'KWZ.Fixed.gap_numeric': (['KWZ.Stability.not_prepared'], ['KWZ.Fixed.peak_bound']),
  'KWZ.Fixed.peak_iff': (['KWZ.Extract.Big.global_upper'], ['KWZ.Short.rare']),
  'KWZ.all_even_oscillation': (['KWZ.Short.rare','KWZ.Stability.sample_recovery'], ['KWZ.Two.lower_limit']),
  'KWZ.theorem_1_2': (['KWZ.Short.rare','KWZ.Stability.sample_recovery','KWZ.Band.odd_powers',
       'KWZ.Family.connected_after','KWZ.Family.degenerate','KWZ.Two.lower_limit'], []),
  'KWZ.uniform_rigidity': (['KWZ.Short.rare'], ['KWZ.Two.lower_limit']),
  'KWZ.Two.lower_limit': (['KWZ.Band.odd_powers','KWZ.Two.no_three'], ['KWZ.Stability.sample_recovery']),
  'KWZ.no_leading_coefficient': (['KWZ.all_even_oscillation'], ['KWZ.Two.lower_limit'])
}
if args.path and not args.root:
    parser.error('--path requires a root')
if not args.root:
    print(len(nodes),'local declarations in',len({row[0] for row in nodes.values()}),'modules')
for root in [args.root] if args.root else checks:
    prev = paths(root)
    modules = sorted({nodes[v][0] for v in prev})
    mathlib = sorted({w for v in prev for w in nodes[v][2]})
    print(root, len(prev),'local declarations',len(modules),'modules',len(mathlib),'mathlib references')
    if not args.root:
        required, excluded = checks[root]
        missing, extra = set(required).difference(prev), set(excluded).intersection(prev)
        if missing or extra:
            sys.exit(f'{root}: missing {missing}, unexpected {extra}')
    if args.path:
        target = args.path
        if target not in nodes:
            sys.exit(f'unknown local target {target}')
        if target not in prev:
            print('no local dependency path')
        else:
            road = []
            while target:
                road.append(target)
                target = prev[target]
            for n in reversed(road):
                print(nodes[n][0],n,sep='\t')
    if args.local:
        for v in sorted(prev):
            print(nodes[v][0],v,sep='\t')
    if args.modules:
        print(*modules,sep='\n')
    if args.mathlib:
        print(*mathlib,sep='\n')
if not args.root:
    print('DEPENDENCY CHECK OK')
