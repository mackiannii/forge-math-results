# Unconditional Extremizer Rigidity, Minimum-Palette Steiner Partition, and Prime Obstruction for Weighted Hitting-Set Adjunction

Complete, unconditional Lean `v4.28.0` / Mathlib `v4.28.0` formalization of the **charging proof of Lemma 7.9**, **instance-wise local-exchange equality rigidity**, **minimum-palette lower bound**, **Steiner-system partition equivalence**, and **arithmetic prime obstruction** for the weighted hitting-set adjunction inequality of Allagan, Bobga Jr., Pereyra, Ngwane, and Gao (*Beyond the First Two Choice-Number Thresholds of Complete Bipartite Graphs*, `arXiv:2612.00371v1`), by Mack Ianni (2026).

Zero unformalized mathematical premises and zero custom Lean axioms are used (`#print axioms` reports only `[propext, Classical.choice, Quot.sound]`).

## Verified Public Theorems (`Challenge.lean` / `Solution.lean`)

All public definitions and theorem statements live in `namespace ExtremizerRigidity`:

1. **`ExtremizerRigidity.branching_tree_extension_bound` (`BranchingBound.lean`):**
   Unconditional proof of Allagan et al., Theorem 2.2 eq. (4): for every `s`-uniform family `A` (`1 ≤ s`) and `C ⊆ colorSet A`,
   $$\sum_{M \in H(A),\; C \subseteq M} s^{-|M|} \le s^{-|C|}.$$
2. **`ExtremizerRigidity.lemma79_lower_bound` (`Lemma79.lean`):**
   Self-contained charging proof of Allagan et al., Lemma 7.9 (`1 ≤ d ≤ s`):
   $$W_s(A \cup \{D\}) \ge \frac{d}{s + d - 1} W_s(A).$$
3. **`ExtremizerRigidity.equality_iff_local_exchange` & `ExtremizerRigidity.equality_implies_card_balance` (`Lemma79.lean`, Theorem 1):**
   For `2 ≤ d ≤ s` and `0 < W_s(A)`, exact equality $W_s(A \cup \{D\}) = \frac{d}{s + d - 1} W_s(A)$ holds **if and only if** `LocalExchangeProperty A D` holds:
   - every `D`-meeting minimal hitting set meets `D` in a singleton (`|T ∩ D| = 1`);
   - every `D`-avoiding minimal hitting set `Q` and `c ∈ D` determine a unique pivot `x ∈ Q` with `insert c (Q.erase x) ∈ H(A)`, a unique missed list `P ∈ A` for `Q.erase x` satisfying `P ∩ D = {c}`, and no other minimal hitting sets inside `insert c Q`;
   - every `D`-meeting `T = insert c C` has a unique missed list `P ∈ A` for `C` with `P ∩ D = {c}` whose avoiding extensions `{insert y C | y ∈ P.erase c}` exhaust `{Q ∈ H(A) | Disjoint Q D ∧ C ⊆ Q}`.
   In particular, equality forces exact cardinality-level balance `d * b_k = (s - 1) * h_k` for every cardinality `k`.
4. **`ExtremizerRigidity.minimum_palette_lower_bound` (`MinimumPalette.lean`, Theorem 2):**
   Under exact equality in Lemma 7.9 (`2 ≤ d ≤ s`), the exterior palette `E = colorSet A \ D` satisfies `|E| ≥ s + d - 2` (with no uniformity or self-duality assumed on `H(A)`).
5. **`ExtremizerRigidity.minimum_palette_iff_steiner_partition` (`SteinerConverse.lean`, Theorem 3):**
   On a finite exterior palette `E` of size `|E| = s + d - 2` (`2 ≤ d ≤ s`), exact equality is attainable (`AttainsEqualityOnPalette E s d`) **if and only if** `d = s` and `E.powersetCard (s - 1)` admits a partition into `s` Steiner systems `S(s - 2, s - 1, 2s - 2)` (both necessity and constructive sufficiency).
6. **`ExtremizerRigidity.steiner_minimum_palette_forces_prime`, `composite_palette_strict_lower_bound`, & `equality_palette_ge_7_at_4_4` (`PrimeObstruction.lean`, `Solution.lean`, Theorem 4):**
   Existence of a Steiner system `S(s - 2, s - 1, 2s - 2)` (`s ≥ 2`) forces `Nat.Prime s` (via `(i + 1) ∣ Nat.choose (s + i) i` at `i = p - 1` for any prime divisor `p ∣ s`). Consequently, for every composite `s` and `d = s`, any equality extremizer requires `|E| ≥ 2s - 1` (in particular, `|E| ≥ 7` at `s = d = 4`).

## Attribution & Context

- **Hitting-set weight functional, Theorem 2.2 eq. (4), and Lemma 7.9:** J. Allagan, B. Bobga Jr., K. Pereyra, F. F. Ngwane, and S. Gao, *Beyond the First Two Choice-Number Thresholds of Complete Bipartite Graphs*, `arXiv:2612.00371v1`.
- **Steiner systems & intersecting hypergraph background:** P. Erdős and L. Lovász (1975), *Problems and results on 3-chromatic hypergraphs and some related questions*, *Infinite and Finite Sets* (Colloq. Math. Soc. János Bolyai 10), and classical `S(t, k, v)` design divisibility.
- **Companion packages in this repository:** [`../allagan-2026-lemma79-sharpness/`](../allagan-2026-lemma79-sharpness/) (explicit `s = d = 3`, `|E| = 4` construction attaining `3/5`) and [`../general-sharp-adjunction/`](../general-sharp-adjunction/) (exact `d / (s + d - 1)` attainment for all `1 ≤ d ≤ s` conditional on GKLO hypergraph designs).

## Modules

- [`Challenge.lean`](Challenge.lean) — Standalone specification of all definitions and target theorem statements (`sorry` placeholders only).
- [`Defs.lean`](Defs.lean) — Shared verbatim definitions compiled under `warningAsError = true`.
- [`BranchingBound.lean`](BranchingBound.lean) — Proof of `branching_tree_extension_bound` and leaf-saturation uniqueness.
- [`Lemma79.lean`](Lemma79.lean) — Proof of `lemma79_lower_bound`, `equality_iff_local_exchange`, and `equality_implies_card_balance`.
- [`MinimumPalette.lean`](MinimumPalette.lean) — Proof of `minimum_palette_lower_bound` and Steiner-partition necessity.
- [`SteinerConverse.lean`](SteinerConverse.lean) — Constructive converse and `minimum_palette_iff_steiner_partition`.
- [`PrimeObstruction.lean`](PrimeObstruction.lean) — Proof of `steiner_minimum_palette_forces_prime`.
- [`Solution.lean`](Solution.lean) — Top-level export module plus `composite_palette_strict_lower_bound` and `equality_palette_ge_7_at_4_4`.
- [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml), [`verify.sh`](verify.sh), [`VERIFICATION_REPORT.md`](VERIFICATION_REPORT.md) — Verification configuration, Palomar metadata, and reproducible audit report.

## Reproducible Verification

```bash
bash verify.sh
```
