#!/usr/bin/env python3
from pathlib import Path
import sys,re
s=Path(sys.argv[1]).read_text()
expected=[
  "Turaudit.Exact.not_erdos_713_ii",
  "Turaudit.Exact.one",
  "Turaudit.Exact.all_large",
  "Turaudit.Exact.ordinary",
  "Turaudit.Exact.at_parameter",
  "Turaudit.Exact.limit_of_strong",
  "Turaudit.Exact.upper",
  "Turaudit.Exact.lower",
  "Turaudit.Exact.all_logs",
  "Turaudit.Exact.actual",
  "Turaudit.Exact.level_lower",
  "Turaudit.Exact.cap_upper",
  "Turaudit.Exact.lift_upper",
  "Turaudit.Exact.Atlas.total",
  "Turaudit.Exact.Patch.capture",
  "Turaudit.Exact.Patch.rare",
  "Turaudit.Exact.Trim.clearance",
  "Turaudit.Exact.View.collision",
  "Turaudit.Exact.Drawing.representation",
  "Turaudit.Exact.Transfer.overlap",
  "Turaudit.Exact.Pull.choose",
  "Turaudit.Mass.eventually_law",
  "Turaudit.Aux.ordinary"
]
r=re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]",s,re.M)
if [name for name,_ in r] != expected:
    raise SystemExit('missing or unexpected root entry')
for name,axioms in r:
    if set(a.strip() for a in axioms.split(',')) != {'propext','Classical.choice','Quot.sound'}:
        raise SystemExit('axiom audit failed for '+name)
print('Verified all',len(r),'printed dependencies. Each uses only propext, Classical.choice and Quot.sound.')
