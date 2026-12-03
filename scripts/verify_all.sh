#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

echo "=== 1. Privacy, Hygiene, Palomar Module & Schema Audit ==="
python3 "$ROOT/scripts/privacy_audit.py"

echo ""
echo "=== 2. Verify Result 1: allagan-2026-lemma79-sharpness ==="
bash "$ROOT/results/allagan-2026-lemma79-sharpness/verify.sh"

echo ""
echo "=== 3. Verify Standalone Library: milliken-taylor-lean4 ==="
bash "$ROOT/results/milliken-taylor-lean4/verify.sh"

echo ""
echo "=== 4. Verify Result 2: erdos-895-hindman-formalization ==="
bash "$ROOT/results/erdos-895-hindman-formalization/verify.sh"

echo ""
echo "ALL_VERIFICATIONS_PASSED"
