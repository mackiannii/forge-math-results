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
#print axioms Erdos600InducedMatching.e_eq_sInf_erdos600Prop
#print axioms Erdos600InducedMatching.density_tendsto_zero
#print axioms Erdos600InducedMatching.canonical_matching_is_induced_and_disjoint
#print axioms Erdos600InducedMatching.induced_matching_extension_admissible_and_card
#print axioms Erdos600InducedMatching.F3_ge_of_induced_matchings
#print axioms Erdos600InducedMatching.exists_infinitely_many_tail_record_orders
#print axioms Erdos600InducedMatching.induced_matching_disproves_part_ii
#print axioms Erdos600InducedMatching.induced_matching_proportional_disproof
#print axioms Erdos600InducedMatching.part_ii_implies_canonical_degree_bound
#print axioms Erdos600InducedMatching.random_vertex_sampling_bound
#print axioms Erdos600InducedMatching.multi_apex_extension_admissible_and_card
#print axioms Erdos600InducedMatching.telescoping_ratio_identity
#print axioms Erdos600InducedMatching.sublinear_cover_disproves_part_ii_r2
#print axioms Erdos600InducedMatching.generalized_fixed_r_multi_apex_disproof
#print axioms Erdos600InducedMatching.two_edge_triangle_replacement_bound
#print axioms Erdos600InducedMatching.extremizer_multi_covered_triangles_bound
#print axioms Erdos600InducedMatching.compressed_cap_one_admissible_and_card
#print axioms Erdos600InducedMatching.uniform_subset_cloning_admissible_and_avg
#print axioms Erdos600InducedMatching.paid_compression_bound
#print axioms Erdos600InducedMatching.lossless_compression_part_i_divergence
#print axioms Erdos600InducedMatching.paid_compression_part_ii_disproof
#print axioms Erdos600InducedMatching.paid_compression_e_part_ii_disproof
#print axioms Erdos600InducedMatching.targeted_cloning_quadratic_decomp
#print axioms Erdos600InducedMatching.targeted_cloning_beats_uniform_ceiling_witness
#print axioms Erdos600InducedMatching.two_population_imbalance_bound
#print axioms Erdos600InducedMatching.two_population_five_sixteenths_bound
#print axioms Erdos600InducedMatching.centered_rayleigh_cloning_bound
#print axioms Erdos600InducedMatching.factor_two_upper_bound
#print axioms Erdos600InducedMatching.paid_compression_gluing_lower_bound
#print axioms Erdos600InducedMatching.lossless_compression_forces_flat_F2
EOF

echo "[4/4] Running fresh independent kernel replay (lean4checker --fresh)..."
CHECKER="${LEAN4CHECKER_BIN:-$(command -v lean4checker || true)}"
if [ -n "$CHECKER" ]; then
  lake env "$CHECKER" --fresh Solution
else
  echo "ERROR: lean4checker not found in PATH (set LEAN4CHECKER_BIN or install https://github.com/leanprover/lean4checker)."
  exit 1
fi

echo "VERIFY_PASS: erdos-600-induced-matching"
