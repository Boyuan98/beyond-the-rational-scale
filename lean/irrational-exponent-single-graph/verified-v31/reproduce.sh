#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out="verification"
mkdir -p "$out"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-5}"
export MATHLIB_NO_CACHE_ON_UPDATE=1
sha256sum -c pnt-provenance/SOURCES.sha256 | tee "$out/upstream.log"
python3 inventory.py --check | tee "$out/inventory.log"
{
    lean --version
    lake --version
    python3 --version
    cat lean-toolchain
} | tee "$out/toolchain.log"
grep -Fq '4.36.0' "$out/toolchain.log"
if [ "$#" -gt 1 ] || { [ "$#" -eq 1 ] && [ "$1" != "--cached" ]; }; then
    echo "Usage: bash reproduce.sh [--cached]" >&2
    exit 2
fi
if [ "${1:-}" != "--cached" ]; then
    mkdir -p .lake/packages
    # Materialize only the pinned release of each direct dependency.
    # Lake resolves the remaining dependencies from the supplied manifest.
    if [ ! -d .lake/packages/mathlib ]; then
        git clone --depth 1 --branch v4.36.0 https://github.com/leanprover-community/mathlib4.git .lake/packages/mathlib
    fi
    if [ ! -d .lake/packages/LeanArchitect ]; then
        git clone --depth 1 --branch v4.36.0 https://github.com/YaelDillies/lean-architect.git .lake/packages/LeanArchitect
    fi
    test "$(git -C .lake/packages/mathlib rev-parse HEAD)" = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
    test "$(git -C .lake/packages/LeanArchitect rev-parse HEAD)" = "b471dd8ff6d67365584217c059b8cd138b555ab6"
    mapfile -t deps < cache-modules.txt
    lake exe cache get "${deps[@]}" > "$out/cache.log" 2>&1
fi
rev=$(git -C .lake/packages/mathlib rev-parse HEAD)
echo "mathlib $rev" | tee -a "$out/toolchain.log"
test "$rev" = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
arev=$(git -C .lake/packages/LeanArchitect rev-parse HEAD)
echo "LeanArchitect $arev" | tee -a "$out/toolchain.log"
test "$arev" = "b471dd8ff6d67365584217c059b8cd138b555ab6"
python3 verify-lock.py | tee "$out/dependencies.log"
lake build Audit >"$out/build.log" 2>&1 || { tail -n 50 "$out/build.log"; exit 1; }
tail -n 4 "$out/build.log"
lake env lean AuditChecks.lean >"$out/axioms.log" 2>&1 || { tail -n 50 "$out/axioms.log"; exit 1; }
lake env lean LimitCheck.lean >"$out/explicit.log" 2>&1 || { tail -n 50 "$out/explicit.log"; exit 1; }
lake env lean SharpCheck.lean >"$out/sharp.log" 2>&1 || { tail -n 50 "$out/sharp.log"; exit 1; }
lake env lean HostCheck.lean >"$out/hosts.log" 2>&1 || { tail -n 50 "$out/hosts.log"; exit 1; }
python3 verify.py "$out" | tee "$out/summary.log"
