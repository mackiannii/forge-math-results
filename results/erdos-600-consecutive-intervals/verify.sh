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
#print axioms Erdos600Intervals.e_eq_sInf_erdos600Prop
#print axioms Erdos600Intervals.partial_duplication_repair
#print axioms Erdos600Intervals.density_tendsto_zero
#print axioms Erdos600Intervals.density_behrend_lower_bound
#print axioms Erdos600Intervals.consecutive_interval_gap
#print axioms Erdos600Intervals.weighted_relative_divergence
#print axioms Erdos600Intervals.structural_reduction_vertex_deletion
#print axioms Erdos600Intervals.structural_reduction_far_pair
EOF

echo "[4/4] Running fresh independent kernel replay (lean4checker --fresh)..."
CHECKER="${LEAN4CHECKER_BIN:-$(command -v lean4checker || true)}"
if [ -n "$CHECKER" ]; then
  lake env "$CHECKER" --fresh Solution
else
  echo "ERROR: lean4checker not found in PATH (set LEAN4CHECKER_BIN or install https://github.com/leanprover/lean4checker)."
  exit 1
fi

echo "VERIFY_PASS: erdos-600-consecutive-intervals"
