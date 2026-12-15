#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lean --version
lake --version
echo ">>> pinned mathlib revision"
grep -m1 'f897ebcf72cd16f89ab4577d0c826cd14afaafc7' lake-manifest.json
echo ">>> lake build"
lake build
echo ">>> source scan"
if grep -nER '(^|[^[:alnum:]_])(sorry|admit|axiom|sorryAx|native_decide|unsafe|implemented_by|extern|partial[[:space:]]+def)([^[:alnum:]_]|$)' KWZ.lean Verify.lean KWZ/; then
  exit 1
fi
echo "SCAN OK"

echo ">>> lake env lean Verify.lean"
expected=$(grep -c '^#print axioms ' Verify.lean)
echo "$expected declarations requested"
lake env lean Verify.lean | awk -v expected="$expected" '
{ print }
/error:|warning:/ { bad=1 }
/depends on axioms:/ {
  n++
  report = $0
  while (report !~ /\]$/ && (getline continuation) > 0) {
    print continuation
    sub(/^[[:space:]]*/, "", continuation)
    report = report " " continuation
  }
  if (report !~ /depends on axioms: \[(propext|Classical[.]choice|Quot[.]sound)(, (propext|Classical[.]choice|Quot[.]sound))*\]$/) {
    print "Check this axiom report",report
    bad=1
  }
}
/does not depend on any axioms/ {n++}
END {
  if (bad || n != expected) {print "Read",n,"of",expected;exit 1}
  print "AXIOM CHECK OK", n
}'
