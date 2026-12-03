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
#print axioms ExtremizerRigidity.branching_tree_extension_bound
#print axioms ExtremizerRigidity.lemma79_lower_bound
#print axioms ExtremizerRigidity.equality_iff_local_exchange
#print axioms ExtremizerRigidity.equality_implies_card_balance
#print axioms ExtremizerRigidity.minimum_palette_lower_bound
#print axioms ExtremizerRigidity.minimum_palette_iff_steiner_partition
#print axioms ExtremizerRigidity.steiner_minimum_palette_forces_prime
#print axioms ExtremizerRigidity.composite_palette_strict_lower_bound
#print axioms ExtremizerRigidity.equality_palette_ge_7_at_4_4
EOF

echo "[4/4] Running fresh independent kernel replay (lean4checker --fresh)..."
CHECKER="${LEAN4CHECKER_BIN:-$(command -v lean4checker || true)}"
if [ -n "$CHECKER" ]; then
  lake env "$CHECKER" --fresh Solution
else
  echo "ERROR: lean4checker not found in PATH (set LEAN4CHECKER_BIN or install https://github.com/leanprover/lean4checker)."
  exit 1
fi

echo "VERIFY_PASS: extremizer-rigidity"
