#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

echo "=== 1. Privacy, Hygiene, Palomar Module & Schema Audit ==="
python3 "$ROOT/scripts/privacy_audit.py"

echo ""
echo "=== 2. Verify General Sharp Adjunction: general-sharp-adjunction ==="
bash "$ROOT/results/general-sharp-adjunction/verify.sh"

echo ""
echo "=== 3. Verify Unconditional 3/5 Sharpness: allagan-2026-lemma79-sharpness ==="
bash "$ROOT/results/allagan-2026-lemma79-sharpness/verify.sh"

echo ""
echo "=== 4. Verify Standalone Library: milliken-taylor-lean4 ==="
bash "$ROOT/results/milliken-taylor-lean4/verify.sh"

echo ""
echo "=== 5. Verify Independent Formalization: erdos-895-hindman-formalization ==="
bash "$ROOT/results/erdos-895-hindman-formalization/verify.sh"

echo ""
echo "ALL_VERIFICATIONS_PASSED"
