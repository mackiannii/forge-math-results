#!/usr/bin/env bash
set -euo pipefail

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$DIR/../.." && pwd)"
cd "$DIR"

echo "[1/4] Building Challenge and Solution via Lake (pinned Lean $(cat lean-toolchain))..."
lake build Challenge Solution

echo "[2/4] Running cross-environment Challenge vs. Solution comparator & transitive axiom audit..."
lake env lean --run "$ROOT/scripts/check_comparator.lean" "$DIR/comparator.json"

echo "[3/4] Running #print axioms spot-check on Solution..."
lake env lean -DwarningAsError=true -DautoImplicit=false --stdin <<'EOF'
import Solution
#print axioms Sharp.factor_dichotomy
#print axioms Sharp.theorem_from_GKLO
#print axioms Sharp.indexed_counterexamples
#print axioms Sharp.exponential_bound_iff
#print axioms Sharp.best_constant
EOF

echo "[4/4] Running fresh independent kernel replay (lean4checker --fresh)..."
CHECKER="${LEAN4CHECKER_BIN:-$(command -v lean4checker || true)}"
if [ -n "$CHECKER" ]; then
  lake env "$CHECKER" --fresh Solution
else
  echo "ERROR: lean4checker not found in PATH (set LEAN4CHECKER_BIN or install https://github.com/leanprover/lean4checker)."
  exit 1
fi

echo "VERIFY_PASS: general-sharp-adjunction"
