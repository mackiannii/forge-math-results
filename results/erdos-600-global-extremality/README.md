# Erdős #600(ii): Global Extremality Structure, Unique-Sum Chord Overlay, and Elliptic Paraboloid Theorems

Complete, unconditional Lean `v4.28.0` / Mathlib `v4.28.0` formalization of global extremality structural theorems, unique-sum chord overlays, guarded-fiber unique-sum persistence, elliptic paraboloid multiplicity bounds, and the concrete `ZMod 101` Operation GHOST seed for **Erdős Problem #600(ii)** (Erdős 1987, Problem 11), establishing:

- **Global extremality structure (`GlobalExtremality.lean`):**
  - Low-codegree non-edge matching gain: every matching `M` of non-edges with `1 ≤ codegree G u v ≤ 2` in an `F_2`-admissible graph `G` admits a subset `I ⊆ M` of size `3 |I| ≥ |M|` such that `G ∪ I` is `F_3`-admissible on `|E(G)| + |I|` edges, giving `F_3(n) - |E(G)| ≥ ⌈|M| / 3⌉` and `F_3(n) - F_2(n) ≥ ⌈ν(L_G) / 3⌉` on extremizers.
  - Bounded-gap exceptional vertex set: `F_3(n) - F_2(n) ≤ K` on an `F_2(n)`-extremizer forces a vertex subset `X` with `|X| ≤ 6K` outside which every non-edge has codegree `0` or `≥ 3`.
  - Dyadic doubling inequality `4 * F_2(n) ≤ F_3(2n)` via 2-blowup and weighted dyadic telescoping along powers `2^k m`.
  - Dyadic telescoping divergence: when `m ≥ 3` and `ρ_2(2^k m) → 0`, both the product `∏ F_3(2^k m) / F_2(2^k m)` and the relative-excess sum `∑ (F_3(2^k m) - F_2(2^k m)) / F_2(2^k m)` diverge to `+∞`.
  - Triangle-overlap graph `D(H)` rigidity: for every `F_3`-admissible graph `H`, every vertex of `D(H)` has degree `≤ 3`, and every triangle `K_3` in `D(H)` extends to a `K_4` whose 4-vertex set is closed under adjacency in `D(H)` (isolated `K_4`-component).
- **Chord overlay & unique-sum persistence (`ChordOverlay.lean`):**
  - Attaching `X–Z` chord layers to the tripartite Ruzsa–Szemerédi graph `RS(G, A)` over an odd-order finite abelian group `G` along a vertex-disjoint matching `M` of non-diagonal unique-sum pairs in a 3-AP-free set `A ⊆ G` yields an `F_3`-admissible graph with `3 |G| |A| + |G| |M|` edges.
  - Single-sphere Behrend unique sums: on any integer sphere `S_R ⊂ ℤ^d`, pairs with squared Euclidean distance `2` have a unique sum representation on `S_R`.
  - Guarded-fiber persistence: lifting a 3-AP-free base `B ⊆ ZMod M` into bounded intervals `F_x ⊆ ZMod p` separated by `hGuard` preserves unique sums from `F_x` against all pairs in `A = ⋃_{w ∈ B} F_w`.
- **Elliptic paraboloid & concrete GHOST seed (`EllipticParaboloid.lean`):**
  - For every odd prime `p` and non-square `ε : ZMod p`, the elliptic paraboloid `P_p = {(x, y, x^2 - ε y^2) : x, y ∈ ZMod p} ⊆ (ZMod p)^3` satisfies `|P_p| = p^2` and is 3-AP-free.
  - Exact `(p + 1)`-multiplicity for sums `P_p + P_p` outside `2 P_p` and differences `2 P_p - P_p` outside `P_p`.
  - Concrete 15-element Operation GHOST seed `B_{101} ⊆ ZMod 101`: cardinality `15`, 3-AP-free, and admitting two vertex-disjoint distinct-element witness triples for every `t ≠ 0` (`a + b - 2c = t`) and every `t` (`a + b - c = t`), checked via kernel `decide` without `native_decide`.

All **13 theorems** are proved **100% unconditionally** from stock Mathlib `v4.28.0`, with zero external mathematical premises, zero `sorry`s in proof modules, zero `native_decide`, `-DwarningAsError=true -DautoImplicit=false`, and standard axioms `[propext, Classical.choice, Quot.sound]` only.

## Verified Public Theorems (`Challenge.lean` / `Solution.lean`)

All public definitions and theorem statements live in `namespace Erdos600GlobalExtremality`:

1. **`Erdos600GlobalExtremality.low_codegree_matching_gain` (`GlobalExtremality.lean`):**
   Matching `M ⊆ lowCodegreeNonEdges G` yields `I ⊆ M` with `M.card ≤ 3 * I.card`, `Admissible (addEdges G I) 3`, `|E(G ∪ I)| = |E(G)| + |I|`, `(M.card + 2) / 3 ≤ F n 3 - |E(G)|`, and `(lowCodegreeMatchingNumber G + 2) / 3 ≤ F n 3 - F n 2` on extremizers.
2. **`Erdos600GlobalExtremality.bounded_gap_exceptional_set` (`GlobalExtremality.lean`):**
   From `F n 3 - F n 2 ≤ K` on an `F_2(n)`-extremizer, produces `X` with `X.card ≤ 6 * K` outside which non-edges have `codegree G u v = 0 ∨ 3 ≤ codegree G u v`.
3. **`Erdos600GlobalExtremality.dyadic_doubling_bound` (`GlobalExtremality.lean`):**
   Proves `∀ n, 4 * F n 2 ≤ F (2 * n) 3` and finite weighted dyadic telescoping `ρ m 2 - ρ (2^K m) 2 ≤ ∑_{k=1}^K (F(2^k m, 3) - F(2^k m, 2)) / (2^k m)^2`.
4. **`Erdos600GlobalExtremality.dyadic_telescoping_divergence` (`GlobalExtremality.lean`):**
   Proves `ρ m 2 / ρ (2^K m) 2 ≤ ∏_{k=1}^K F(2^k m, 3) / F(2^k m, 2)` and divergence to `atTop` of both the ratio product and relative-excess sum when `3 ≤ m` and `ρ_2(2^k m) → 0`.
5. **`Erdos600GlobalExtremality.triangle_overlap_max_deg_three` (`GlobalExtremality.lean`):**
   Every vertex of `triangleOverlapGraph H` has degree `≤ 3` when `IsAdmissibleOn 3 H`.
6. **`Erdos600GlobalExtremality.triangle_overlap_k3_forces_k4` (`GlobalExtremality.lean`):**
   Any `K_3` (`t₁, t₂, t₃`) in `triangleOverlapGraph H` extends to a `K_4` (`{t₁, t₂, t₃, t₄}`) with no edges leaving `{t₁, t₂, t₃, t₄}`.
7. **`Erdos600GlobalExtremality.unique_sum_chord_overlay_rs` (`ChordOverlay.lean`):**
   For odd-order finite abelian `G`, 3-AP-free `A ⊆ G`, and vertex-disjoint matching `M` of non-diagonal unique-sum pairs in `A`, `rsChordGraph A M` is `IsAdmissibleOn 3` with `3 * |G| * |A| + |G| * |M|` edges.
8. **`Erdos600GlobalExtremality.single_sphere_behrend_unique_sum` (`ChordOverlay.lean`):**
   Points `a₁, a₂, b₁, b₂ ∈ ℤ^d` of equal squared norm `vecNormSq = R` with `vecNormSq (a₁ - a₂) = 2` and `b₁ + b₂ = a₁ + a₂` satisfy `{b₁, b₂} = {a₁, a₂}`.
9. **`Erdos600GlobalExtremality.guarded_fiber_unique_sum_persistence` (`ChordOverlay.lean`):**
   Any `a' + b' = a₁ + a₂` with `a₁, a₂ ∈ F_x` and `a', b' ∈ ⋃_{w ∈ B} F_w` must have `a', b' ∈ F_x` under the 3-AP-free base and gap hypotheses.
10. **`Erdos600GlobalExtremality.elliptic_paraboloid_3ap_free` (`EllipticParaboloid.lean`):**
    `(paraboloidSet p ε).card = p^2 ∧ IsThreeAPFree (paraboloidSet p ε)` for odd prime `p` and non-square `ε : ZMod p`.
11. **`Erdos600GlobalExtremality.elliptic_paraboloid_sum_multiplicity` (`EllipticParaboloid.lean`):**
    Exact `(p + 1)` sum representations in `P_p × P_p` for every `w ∉ 2 P_p`.
12. **`Erdos600GlobalExtremality.elliptic_paraboloid_twominus_multiplicity` (`EllipticParaboloid.lean`):**
    Exact `(p + 1)` solutions `(a, b) ∈ P_p × P_p` to `2a - b = w` for every `w ∉ P_p`.
13. **`Erdos600GlobalExtremality.ghost_seed_101_properties` (`EllipticParaboloid.lean`):**
    `ghostSeed101.card = 15`, `IsThreeAPFree ghostSeed101`, and disjoint 6-element witness triples in `ghostSeed101` for `a + b - 2c = t` (`t ≠ 0`) and `a + b - c = t` (`∀ t : ZMod 101`).

## Modules

- [`Challenge.lean`](Challenge.lean) — Standalone specification of all shared definitions and all 13 target theorem statements (`sorry` placeholders only).
- [`Defs.lean`](Defs.lean) — Shared verbatim definitions and core helpers compiled under `warningAsError = true`.
- [`GlobalExtremality.lean`](GlobalExtremality.lean) — Proofs of Theorems 1–6.
- [`ChordOverlay.lean`](ChordOverlay.lean) — Proofs of Theorems 7–9.
- [`EllipticParaboloid.lean`](EllipticParaboloid.lean) — Proofs of Theorems 10–13.
- [`Solution.lean`](Solution.lean) — Top-level export module.
- [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml), [`verify.sh`](verify.sh) — Verification configuration, metadata, and reproducible audit script.

## Reproducible Verification

```bash
bash verify.sh
```
