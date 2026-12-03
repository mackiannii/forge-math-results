# Staged Community Database Correction: `erdosproblems.com/895`

> **STAGED — NOT SUBMITTED.** Review and finalize `<PUBLIC_REPO_URL>` before posting to the `erdosproblems.com` issue tracker / comment thread.

## Suggested Subject

`Problem #895: Literature resolution of the arbitrary finite-k Hindman variant (Łuczak–Rödl–Schoen 1998) vs. disproved infinite variant (Deuber–Gunderson–Hindman–Strauss 1997)`

## Suggested Correction Text

Regarding the Hindman-set generalization noted on `erdosproblems.com/895`, there is an important distinction between the **finite-dimensional** and **infinite-dimensional** versions, both of which were resolved in the late 1990s:

1. **Finite-dimensional arbitrary-$k$ Hindman sets (PROVED, 1998):**
   For every $m \ge 3$ and every finite $k \ge 1$, every $K_m$-free graph on $\mathbb{Z}^+$ contains $a_1 < \dots < a_k$ whose nonempty finite sums $\mathrm{FS}(a_1, \dots, a_k)$ form an independent set (and hence by compactness the same holds on $\{1, \dots, n\}$ for all $n \ge N(m, k)$).
   - **Primary reference:** T. Łuczak, V. Rödl, and T. Schoen, *"Independent finite sums in graphs defined on the natural numbers"*, *Discrete Mathematics* 181(1–3) (1998), 289–294, **Theorem 5** (`https://doi.org/10.1016/S0012-365X(97)00064-2`).
   - **Corroboration & generalization:** D. S. Gunderson, I. Leader, H. J. Prömel, and V. Rödl, *"Independent Deuber sets in graphs on the natural numbers"*, *J. Combin. Theory Ser. A* 103(2) (2003), 305–322, **Section 2** (`https://doi.org/10.1016/S0097-3165(03)00100-6`).

2. **Infinite-dimensional Hindman sets (DISPROVED, 1997):**
   Hajnal's infinite variant — asking whether every triangle-free graph on $\mathbb{Z}^+$ contains an *infinite* set $A \subseteq \mathbb{Z}^+$ with $\mathrm{FS}(A)$ independent — is **false**:
   - **Primary reference:** W. A. Deuber, D. S. Gunderson, N. Hindman, and D. Strauss, *"Independent finite sums for $K_m$-free graphs"*, *J. Combin. Theory Ser. A* 78(2) (1997), 171–198 (`https://doi.org/10.1006/jcta.1996.2760`).

3. **Lean 4 Formalizations (Triangle-Free Finite-$k$ Case):**
   A Lean 4 formalization of `Erdos895.erdos_895.variants.hindman` was merged in `lefttosolve2/open-math-agents` (PR #3096, `DavidLi-Waibibabo`, 2026-11-27); an independent modular Lean 4.28.0 formalization (with a standalone Galvin–Glazer ultrafilter formalization of the Infinite Milliken–Taylor Theorem, verified via `lean4checker --fresh` under standard axioms only) is also available at `https://github.com/mackiannii/forge-math-results` (no claim of original mathematical resolution or first formalization is made).

**Suggested database update:** Clarify on Problem #895 that the arbitrary finite-$k$ independent Hindman-set variant is solved by Łuczak–Rödl–Schoen (1998, Theorem 5), while the infinite independent Hindman-set variant was disproved by Deuber–Gunderson–Hindman–Strauss (1997). (Quantitative bounds on the minimal threshold $N(3, k)$ for $k \ge 3$ remain a separate quantitative question.)
