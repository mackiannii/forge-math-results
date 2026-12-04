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
#print axioms Erdos600GlobalExtremality.low_codegree_matching_gain
#print axioms Erdos600GlobalExtremality.bounded_gap_exceptional_set
#print axioms Erdos600GlobalExtremality.dyadic_doubling_bound
#print axioms Erdos600GlobalExtremality.dyadic_telescoping_divergence
#print axioms Erdos600GlobalExtremality.triangle_overlap_max_deg_three
#print axioms Erdos600GlobalExtremality.triangle_overlap_k3_forces_k4
#print axioms Erdos600GlobalExtremality.unique_sum_chord_overlay_rs
#print axioms Erdos600GlobalExtremality.single_sphere_behrend_unique_sum
#print axioms Erdos600GlobalExtremality.guarded_fiber_unique_sum_persistence
#print axioms Erdos600GlobalExtremality.elliptic_paraboloid_3ap_free
#print axioms Erdos600GlobalExtremality.elliptic_paraboloid_sum_multiplicity
#print axioms Erdos600GlobalExtremality.elliptic_paraboloid_twominus_multiplicity
#print axioms Erdos600GlobalExtremality.ghost_seed_101_properties
EOF

echo "[4/4] Running fresh independent kernel replay (lean4checker --fresh)..."
CHECKER="${LEAN4CHECKER_BIN:-$(command -v lean4checker || true)}"
if [ -n "$CHECKER" ]; then
  lake env "$CHECKER" --fresh Solution
else
  echo "ERROR: lean4checker not found in PATH (set LEAN4CHECKER_BIN or install https://github.com/leanprover/lean4checker)."
  exit 1
fi

echo "VERIFY_PASS: erdos-600-global-extremality"
