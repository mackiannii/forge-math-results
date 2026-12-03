# Literature & Prior-Art Audit: Erdős Problem #895 (`erdos_895.variants.hindman`)

**Audit Date:** 2026-12-03  
**Conclusion:** **ESTABLISHED IN PRIOR ART (1998).** No claim of novel mathematical resolution is made. This audit documents the primary literature, the stale `open` labels in open-problem databases, the distinction between the proved finite-dimensional theorem and the disproved infinite-dimensional variant, and the search for prior Lean 4 formalizations.

---

## 1. Primary Literature Chain (Verified via Crossref, OpenAlex, and Open-Access Surveys)

1. **P. Erdős (1995)**, *"On some problems in combinatorial set theory"*, *Publ. Inst. Math. (Beograd) (N.S.)* 57 (1995), 61–65. Poses the Erdős–Hajnal questions on independent additive structures in triangle-free graphs on $\mathbb{Z}^+$.
2. **W. A. Deuber, D. S. Gunderson, N. Hindman, and D. Strauss (1997)**, *"Independent finite sums for $K_m$-free graphs"*, *J. Combin. Theory Ser. A* 78(2) (1997), 171–198 (`doi:10.1006/jcta.1996.2760`).
   - **Result:** Constructs a $K_3$-free graph on $\mathbb{Z}^+$ containing **no infinite** independent finite-sums set $\mathrm{FS}(A)$ (settling the infinite-dimensional Hajnal conjecture in the **negative**).
3. **T. Łuczak, V. Rödl, and T. Schoen (1998)**, *"Independent finite sums in graphs defined on the natural numbers"*, *Discrete Mathematics* 181(1–3) (1998), 289–294, **Theorem 5** (`doi:10.1016/S0012-365X(97)00064-2`).
   - **Result:** Proves that for all positive integers $m \ge 3$ and $d \ge 1$, every $K_m$-free graph on $\mathbb{Z}^+$ contains $a_1, \dots, a_d \in \mathbb{Z}^+$ such that $\mathrm{FS}(\{a_1, \dots, a_d\})$ is an independent set. By compactness, this immediately yields the finitary statement on $\{1, \dots, n\}$ for $n \ge N(m, d)$, of which `Erdos895.erdos_895.variants.hindman` is the $m = 3$ (triangle-free) special case.
   - **Verified Crossref Bibliography (5 references):** Deuber–Gunderson–Hindman–Strauss (1997), Deuber (1978), Furstenberg (1989, *Idempotents in compact semigroups and Ramsey theory*), Milliken (1975, *Ramsey's Theorem with sums or unions*), and Taylor (1976, *A canonical partition relation for finite subsets of $\omega$*).
4. **D. S. Gunderson, I. Leader, H. J. Prömel, and V. Rödl (2003)**, *"Independent Deuber sets in graphs on the natural numbers"*, *J. Combin. Theory Ser. A* 103(2) (2003), 305–322, **Section 2** (`doi:10.1016/S0097-3165(03)00100-6`).
   - Corroborates Łuczak–Rödl–Schoen (1998) and generalizes independent additive configurations in $K_m$-free graphs to Deuber $(m, p, c)$-sets.
5. **Open-Access Corroborating Texts Directly Inspected:**
   - D. S. Gunderson and H. Lefmann (2013), *"Graphs on Affine and Linear Spaces and Deuber Sets"*, *Electron. J. Combin.* 20(2) (2013), #P47 (`doi:10.37236/2732`), Section 1 & References [4, 10, 12].
   - University of Manitoba M.Sc. thesis *"On partition regular systems"* (2017, `http://hdl.handle.net/1993/32418`), Chapter 9, Section 9.1, Theorem 9.1.1 (quoting Łuczak–Rödl–Schoen 1998 verbatim).

---

## 2. Database Label Discrepancy (`erdosproblems.com` & `formal-conjectures`)

As of 2026-12-03:
- **`erdosproblems.com/895`** marked the base Schur-triple case ($k = 2$) as solved (Barber, $n \ge 18$), while describing Hajnal's general finite-$k$ Hindman-set question as open without referencing Łuczak–Rödl–Schoen (1998) Theorem 5 or distinguishing it from the false infinite-dimensional version of Deuber–Gunderson–Hindman–Strauss (1997).
- **`google-deepmind/formal-conjectures`** (`FormalConjectures/ErdosProblems/895.lean`, lines 62–76) mirrored that description, tagging `Erdos895.erdos_895.variants.hindman` as `@[category research open, question, AMS 5]`.

Staged correction proposals for both `google-deepmind/formal-conjectures` and `erdosproblems.com/895` are prepared in `submissions/` (awaiting human approval before submission).

---

## 3. Search for Prior Lean 4 Formalizations (2026-12-03)

| Source Checked | Finding |
| --- | --- |
| **`lefttosolve2/open-math-agents` PR #3096** (`proofs/Erdos895.erdos_895.variants.hindman.lean`, handle `DavidLi-Waibibabo`, merged `2026-11-27`) | **Prior Lean 4 formalization of `Erdos895.erdos_895.variants.hindman` (`29,957` bytes).** Explicitly credited here as formalization prior art; consequently, we do **not** claim first formalization and do **not** submit a duplicate proof to LeftToSolve. |
| **`plby/lean-proofs`** (`src/latest/ErdosProblems/Erdos895.lean`, commit `8822f7dd`) | Directly inspected full 275-line file: proves ONLY the base $k = 2$ Schur-triple case (`erdos_895` and `n >= 18`). Zero mentions of `hindman` or `milliken`. |
| **Stock Mathlib `v4.28.0`** (`Mathlib.Combinatorics.Hindman`) | Contains Hindman's Finite Sums Theorem (`FS_partition_regular`, `exists_FS_of_finite_cover`) via idempotent ultrafilters, but does **not** include the Infinite Milliken–Taylor Theorem. |
| **GitHub / Web search** (`"Milliken-Taylor" "Lean 4"`, `"MillikenTaylor"`) | No standalone reusable Lean 4 formalization of the Infinite Milliken–Taylor Theorem found in Mathlib `v4.28.0` or Palomar as of 2026-12-03 (packaged separately in `results/milliken-taylor-lean4/`). |

---

## 4. Remaining Uncertainty

- **Proof-text comparison with LRS (1998):** The Elsevier full text of Łuczak–Rödl–Schoen (1998) was not accessible without subscription during this audit; our proof-method comparison therefore relies strictly on Crossref reference metadata (confirming Milliken 1975, Taylor 1976, and Furstenberg 1989) and secondary surveys (Gunderson–Lefmann 2013; UManitoba 2017). Accordingly, we claim only an **unconditional Lean 4 formalization** of the $m = 3$ theorem, not mathematical novelty of the underlying proof idea.
- **Unindexed private Lean repos:** Private or very recent Lean formalizations not indexed by GitHub/web search as of 2026-12-03 cannot be completely excluded.
