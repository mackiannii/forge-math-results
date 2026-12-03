# Critical Supports in the Trace-One Schrijver Semidefinite Program

Lean 4.28.0 / Mathlib `v4.28.0` formalization refuting **Chung and Richardson's Conjecture 5.7** (restated as **Conjecture 2.8** in Liu and Yuan, `arXiv:2612.01591v1`) using a 6-vertex, 10-edge witness (`overline{P_6}`, the complement of the 6-vertex path `0–1–5–4–2–3`), together with a completely positive optimal-face entry identity and an infinite 3-colorable obstruction family.

## Verified Public Theorems (`Challenge.lean` / `Solution.lean`)

Zero custom Lean axioms and zero external mathematical hypotheses are used (`#print axioms` reports only `[propext, Classical.choice, Quot.sound]`):

1. **`SchrijverCritical.verified_disproof` (`¬ TargetConjecture`):** Refutes Chung–Richardson Conjecture 5.7 / Liu–Yuan Conjecture 2.8 unconditionally via the 6-vertex, 10-edge graph `overline{P_6}` and rank-3 PSD matrix `B` (`SchrijverCritical/Full.lean`). Three kernel vectors `z0, z1, z2` of `B` pass to every positive-weight PSD summand `X` in any convex decomposition, forcing entries `X 0 3 = 5/24`, `X 0 2 = 1/24`, `X 0 5 = 1/6`, and `X 2 5 = 1/12` so triangle `0-2-5` survives deletion of edge `0-3` (`σ = 3`).
2. **`SchrijverCritical.verified_partial` (`PartialBreakthrough`):** Certifies optimality of `B` on `overline{P_6}` (`schrijverObj B = 3`, `edgeSupportGraph B = G`), failure of `σ`-criticality (`IsSchrijverValue (deleteEdge G 0 3) 3`), and non-membership of `B` in the completely positive cone (`SchrijverCritical/Partial.lean`).
3. **`SchrijverCritical.cp_optimal_eq_13_14`:** For every completely positive optimal matrix `X` on `overline{P_6}`, proves the necessary optimal-face identity `X 1 3 = X 1 4`, whereas the explicit witness satisfies `B 1 3 = 1/24 ≠ 1/12 = B 1 4` (`SchrijverCritical/Partial.lean`).
4. **`SchrijverCritical.family_obstruction`:** Proves that **every 3-colorable finite graph `K` containing `overline{P_6}` as a subgraph** (with arbitrary extra vertices and edges) admits an optimal Schrijver matrix of objective value `3` with no critical-support convex decomposition (`SchrijverCritical/Family.lean`).

## Prior-Art Attribution & Companion Notes

- **Original conjecture:** Fan Chung and Ross M. Richardson, *Weighted Laplacians and the Sigma Function of a Graph* ([`sigma.pdf`](https://fanchung.ucsd.edu/wp/sigma.pdf)), Conjecture 5.7.
- **Modern restatement & original disproof (prior art):** Xin Liu and Xiying Yuan, *$A_\alpha$-matrix thresholds, Schrijver number, and the clique number* (`arXiv:2612.01591v1`, [§2.2](https://arxiv.org/html/2612.01591v1#S2.SS2)), Conjecture 2.8 and **Theorem 2.9**, which first disproved the conjecture using the 6-vertex, 12-edge graph `K_{2,2,2}`.
- **Distinct contributions in this package:**
  - **Tighter 10-edge formal witness & infinite 3-colorable family:** Machine-checked in Lean 4 (`SchrijverCritical/Partial.lean`, `SchrijverCritical/Full.lean`, `SchrijverCritical/Family.lean`).
  - **Minimum-order lower bound (`n = 6`):** [`minimum-order.md`](minimum-order.md) gives a written proof that every graph on at most 5 vertices satisfies the conjecture, so 6 is the minimum counterexample order.
  - **9-edge counterexample certificate:** [`nine-edge-certificate.md`](nine-edge-certificate.md) and [`nine_edge_certificate.py`](nine_edge_certificate.py) give an integer-verified 6-vertex, 9-edge Gram matrix and written structural proof reducing critical optimal supports to triangles (minimum edge count remains open).
  - **Detailed note:** [`full-proof-note.md`](full-proof-note.md) summarizes the 10-edge witness and linear face certificates.

## Reproduction

```bash
bash verify.sh
python3 nine_edge_certificate.py
```

`verify.sh` runs `lake build Challenge Solution`, cross-environment `Challenge`/`Solution` statement comparison (`../../scripts/check_comparator.lean`), transitive `#print axioms` audit, and fresh kernel replay (`lean4checker --fresh Solution`).
