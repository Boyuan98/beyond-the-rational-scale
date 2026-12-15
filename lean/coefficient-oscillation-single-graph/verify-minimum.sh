#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lake build KWZ.Threshold
lake env lean Minimum.lean | awk '
{ print }
/error:|warning:/ {bad=1}
/depends on axioms:/ {
  n++
  if ($0 !~ /depends on axioms: \[propext, Classical[.]choice, Quot[.]sound\]$/) bad=1
}
END { if (n != 4 || bad) exit 1; print "MINIMUM CHECK OK",n }'
lake env lean --run KernelReplay.lean minimum
