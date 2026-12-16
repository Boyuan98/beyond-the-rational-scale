#!/usr/bin/env bash
# The three statements in this optional corollary file are additional
# to the source inventory in Audit/.
set -euo pipefail
cd "$(dirname "$0")"
test -r .lake/build/lib/lean/Audit/IrrationalSharp.olean
mkdir -p verification
{
  lake env lean -o .lake/build/lib/lean/Consequences.olean Consequences.lean
  lake env lean RatiosCheck.lean
} 2>&1 | tee verification/ratios.log
for n in ratio_high ratio_low same_graph_limits; do
  grep -Fq "'Turaudit.Result.$n' depends on axioms: [propext, Classical.choice, Quot.sound]" verification/ratios.log
done
if grep -Eq 'sorryAx|error:|warning:' verification/ratios.log; then exit 1; fi
