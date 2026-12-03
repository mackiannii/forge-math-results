#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

echo "=== 1. Privacy, Hygiene, Palomar Module & Schema Audit ==="
python3 "$ROOT/scripts/privacy_audit.py"

echo ""
echo "=== 2. Verify General Sharp Adjunction: general-sharp-adjunction ==="
bash "$ROOT/results/general-sharp-adjunction/verify.sh"

echo ""
echo "=== 3. Verify Unconditional Infinite Geometric Extremizers: infinite-geometric-extremizers ==="
bash "$ROOT/results/infinite-geometric-extremizers/verify.sh"

echo ""
echo "=== 4. Verify Unconditional Extremizer Rigidity: extremizer-rigidity ==="
bash "$ROOT/results/extremizer-rigidity/verify.sh"

echo ""
echo "=== 5. Verify Unconditional 3/5 Sharpness: allagan-2026-lemma79-sharpness ==="
bash "$ROOT/results/allagan-2026-lemma79-sharpness/verify.sh"

echo ""
echo "=== 6. Verify Standalone Library: milliken-taylor-lean4 ==="
bash "$ROOT/results/milliken-taylor-lean4/verify.sh"

echo ""
echo "=== 7. Verify Schrijver SDP Critical Supports: schrijver-sdp-critical-support ==="
bash "$ROOT/results/schrijver-sdp-critical-support/verify.sh"

echo ""
echo "=== 8. Verify Erdős #600 Consecutive Intervals & Structural Reductions: erdos-600-consecutive-intervals ==="
bash "$ROOT/results/erdos-600-consecutive-intervals/verify.sh"

echo ""
echo "=== 9. Verify Erdős #600(ii) Induced-Matching Framework & Disproof Criterion: erdos-600-induced-matching ==="
bash "$ROOT/results/erdos-600-induced-matching/verify.sh"

echo ""
echo "=== 10. Verify Independent Formalization: erdos-895-hindman-formalization ==="
bash "$ROOT/results/erdos-895-hindman-formalization/verify.sh"

echo ""
echo "ALL_VERIFICATIONS_PASSED"
