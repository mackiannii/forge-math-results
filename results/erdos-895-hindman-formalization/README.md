# Complete Lean 4 Formalization of Erdős Problem #895 (Finite-Dimensional Independent Hindman Sets)

## Exact Claim & Prior-Art Notice

- **Published Strictly as an Independent Rediscovery & Modular Formalization:**
  - **Mathematical prior art:** Proved in **strictly greater generality** (for all $K_m$-free graphs, $m \ge 3$) by **T. Łuczak, V. Rödl, and T. Schoen** (*Discrete Mathematics* 181, 1998, 289–294, Theorem 5, `doi:10.1016/S0012-365X(97)00064-2`), and corroborated by **D. S. Gunderson, I. Leader, H. J. Prömel, and V. Rödl** (*J. Combin. Theory Ser. A* 103(2), 2003, 305–322, Section 2, `doi:10.1016/S0097-3165(03)00100-6`). The **infinite-dimensional** Hindman variant is **false** for $K_3$-free graphs (**Deuber, Gunderson, Hindman, and Strauss**, *JCTA* 78(2), 1997, 171–198, `doi:10.1006/jcta.1996.2760`).
  - **Formalization prior art:** A prior Lean 4 formalization of `Erdos895.erdos_895.variants.hindman` was merged on `2026-11-27` in `lefttosolve2/open-math-agents` (PR #3096, `proofs/Erdos895.erdos_895.variants.hindman.lean`, handle `DavidLi-Waibibabo`). The base $k = 2$ case (`n ≥ 18`) was previously formalized in `plby/lean-proofs` (`Erdos895.lean`), and 1-dimensional Hindman's theorem is in `Mathlib.Combinatorics.Hindman`.
- **Actual Contribution:**
  1. An **independent, modular, unconditional Lean 4.28.0 formalization** of `Erdos895.erdos_895.variants.hindman` with zero staged hypotheses, zero `sorry`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), accompanied by a standalone reusable Infinite Milliken–Taylor library in [`results/milliken-taylor-lean4/`](../milliken-taylor-lean4/).
  2. A **database correction** distinguishing the proved finite-dimensional theorem (1998) from the disproved infinite-dimensional variant (1997), fixing the stale `open` label on `erdosproblems.com/895` and `FormalConjectures`.
- **Limitations:** Formalizes only the $m = 3$ (triangle-free) case specified in `FormalConjectures`, not the full $K_m$-free ($m \ge 4$) generality of Łuczak–Rödl–Schoen (1998) Theorem 5 or the infinite-dimensional counterexample of Deuber et al. (1997).

## Files

- [`Challenge.lean`](Challenge.lean) — Exact `Erdos895.erdos_895.variants.hindman` statement (stock Mathlib only, `sorry` placeholder).
- [`MillikenTaylor.lean`](MillikenTaylor.lean) — Galvin–Glazer idempotent-ultrafilter proof of Infinite Milliken–Taylor and simultaneous multi-length homogenization (`iterated_milliken_taylor`).
- [`TriangleGadget.lean`](TriangleGadget.lean) — Binary block encoding, run compression, and universal closed-form recursive transitive-triangle gadget.
- [`Compactness.lean`](Compactness.lean) — Tychonoff compactness reduction from `Set.Icc 1 n` to infinite graphs on `ℕ`.
- [`Solution.lean`](Solution.lean) — Complete proof of `Erdos895.erdos_895.variants.hindman`.
- [`comparator.json`](comparator.json) — Palomar / `leanprover/comparator` configuration.
- [`formalization.yaml`](formalization.yaml) — Palomar-compliant `v0.4` metadata.
- [`MANUSCRIPT.md`](MANUSCRIPT.md) — Mathematical exposition and proof-mechanism comparison against LRS (1998) / DGHS (1997) / GLPR (2003).
- [`LITERATURE_AUDIT.md`](LITERATURE_AUDIT.md) — Primary literature chain and database-label audit.
- [`VERIFICATION_REPORT.md`](VERIFICATION_REPORT.md) — Fresh kernel replay, comparator, axiom audit, and SHA-256 checksums.
- [`verify.sh`](verify.sh) — Reproducible verification script.

## Reproducible Verification

```bash
bash verify.sh
```
