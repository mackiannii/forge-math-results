# General Sharp Adjunction: Exact Optimal Constant `d / (s + d - 1)` for Every `1 ≤ d ≤ s`

Lean 4.28.0 / Mathlib `v4.28.0` formalization establishing that the weighted hitting-set adjunction lower bound `d / (s + d - 1)` of Allagan, Bobga, Pereyra, Ngwane, and Gao (*Beyond the First Two Choice-Number Thresholds of Complete Bipartite Graphs*, `arXiv:2612.00371v1`, Lemma 7.9) is **exact for every integer pair `1 ≤ d ≤ s`**, together with the **complete validity classification** of their Conjecture 8.3 (*Sharp adjunction*): the exponential factor `1 - exp(-d/s)` holds universally if and only if `d ≤ 2`.

## Verified Public Theorems (`Challenge.lean` / `Solution.lean`)

1. **`Sharp.factor_dichotomy` (Unconditional):** For `0 < d ≤ s`, `d / (s + d - 1) < 1 - exp(-d/s) ↔ 3 ≤ d` and `1 - exp(-d/s) < d / (s + d - 1) ↔ d ≤ 2`.
2. **`Sharp.theorem_from_GKLO` (Conditional on GKLO complete-host existence):** Given `Sharp.Tile.CompleteDesignExistence`, for every `1 ≤ d ≤ s` there exist a finite `s`-uniform indexed list family `A` and `d`-set `D` with `0 < indexedWeight s A` and `indexedWeight s (D :: A) / indexedWeight s A = d / (s + d - 1)`.
3. **`Sharp.indexed_counterexamples` (Conditional on GKLO complete-host existence):** Strict counterexamples to Conjecture 8.3 at every integer pair `3 ≤ d ≤ s`.
4. **`Sharp.exponential_bound_iff` (Conditional on GKLO + Lemma 7.9):** `BoundAt s d (1 - exp(-d/s)) ↔ d ≤ 2`.
5. **`Sharp.best_constant` (Conditional on GKLO + Lemma 7.9):** `IsGreatest {b : ℝ | BoundAt s d b} (d / (s + d - 1))`.

## Explicit Disclosure of Published Unformalized Mathematical Dependencies

Zero custom Lean axioms are introduced (`#print axioms` reports only `[propext, Classical.choice, Quot.sound]`). The two published external theorems used are passed explicitly as Lean theorem hypotheses:

1. **`Sharp.Tile.CompleteDesignExistence`** (`SharpAdj/DesignInput.lean`): The complete-host, multiplicity-one case of the hypergraph decomposition theorem of S. Glock, D. Kühn, A. Lo, and D. Osthus, *The Existence of Designs via Iterative Absorption: Hypergraph F-Designs for Arbitrary F*, *Memoirs of the American Mathematical Society* 284 (2023), no. 1406, Theorem 1.1 (`arXiv:1611.06827`). The reduction from the decorated pattern to an ordinary complete-host `F`-design and every `i`-degree divisibility condition (`HostDivisible`) are formally proved in Lean (`SharpAdj/DesignInput.lean`).
2. **`lower : Sharp.BoundAt s d (d / (s + d - 1))`** (`SharpAdj/SharpConsequences.lean`, `SharpAdj/BestConstant.lean`): The universal lower bound proved in Allagan et al., `arXiv:2612.00371v1`, Lemma 7.9.

## Prior-Art Attribution

- **Problem & universal lower bound:** J. Allagan, B. Bobga Jr., K. Pereyra, F. F. Ngwane, and S. Gao, `arXiv:2612.00371v1` (Lemma 7.9, Proposition 7.10, Conjecture 8.3).
- **First refutation of Conjecture 8.3:** The Omega Institute (`trureturing`, PR #38249, `allagan-et-al-2026-sharp-adjunction.html`) refuted Conjecture 8.3 at `s = d = 3` via an 8-list family attaining ratio `5/8 = 0.625`, leaving the exact optimal constant open.
- **Unconditional finite-case companion in this repository:** [`../allagan-2026-lemma79-sharpness/`](../allagan-2026-lemma79-sharpness/) (unconditional `3/5` at `s = d = 3` via `A10`). Additional unconditional companions (infinite geometric `4/7` extremizers and extremizer rigidity / Lemma 7.9) are being verified for separate release.

## Manuscript & Structural Companion

- Full LaTeX manuscript: [`manuscript.tex`](manuscript.tex) (proving universal attainment, divisibility, typicality, and structural consequences).
- Structural companion notes & exact verification scripts: [`structure/README.md`](structure/README.md) (universal palette lower bounds $N \ge s - 2 + \lceil 2\sqrt{s-1} \rceil$ and $N \ge s + d$ outside the minimum-palette Steiner model, exact `N(5,3) = 9` with Small Witt design $S(4,5,11)$ uniqueness, `N(4,4) \ge 10` reduction, exact width-4 two-half spectrum, projective-line geometry recovery, and exponential orbit counting).

## Reproduction

```bash
./verify.sh
```

Runs `lake build Challenge Solution`, cross-environment `Challenge`/`Solution` definitional comparison (`../../scripts/check_comparator.lean`), transitive `#print axioms` audit, and fresh kernel replay (`lean4checker --fresh Solution`).
