# Staged Pull Request: `google-deepmind/formal-conjectures` — Update `ErdosProblems/895.lean` Status & Link Formal Proof

> **STAGED — NOT SUBMITTED.** Replace `<PUBLIC_PROOF_URL_OR_PALOMAR_LINK>` once published and approved.

## Proposed PR Title

`Update ErdosProblems/895.lean: erdos_895.variants.hindman solved (Łuczak–Rödl–Schoen 1998) + Lean 4 formalization`

## Proposed PR Description

### Summary
`Erdos895.erdos_895.variants.hindman` in `FormalConjectures/ErdosProblems/895.lean` is currently tagged `@[category research open]`, noting *"The general question of an independent Hindman set remains open."*

However, the arbitrary finite-dimensional independent finite-sums theorem was already established in strictly greater generality (for all $K_m$-free graphs, $m \ge 3$) in 1998:

- **Finite-dimensional theorem (TRUE — established 1998):** T. Łuczak, V. Rödl, and T. Schoen, *"Independent finite sums in graphs defined on the natural numbers"*, *Discrete Mathematics* 181 (1998), 289–294, **Theorem 5** (`doi:10.1016/S0012-365X(97)00064-2`), proved that for all $m \ge 3$ and $k \ge 1$, every $K_m$-free graph on $\mathbb{Z}^+$ contains $a_1, \dots, a_k$ whose nonempty finite sums form an independent set (giving the finitary statement on $\{1, \dots, n\}$ by compactness). Corroborated in D. S. Gunderson, I. Leader, H. J. Prömel, and V. Rödl, *"Independent Deuber sets in graphs on the natural numbers"*, *J. Combin. Theory Ser. A* 103(2) (2003), 305–322, Section 2 (`doi:10.1016/S0097-3165(03)00100-6`).
- **Infinite-dimensional variant (FALSE — disproved 1997):** W. A. Deuber, D. S. Gunderson, N. Hindman, and D. Strauss, *"Independent finite sums for $K_m$-free graphs"*, *J. Combin. Theory Ser. A* 78(2) (1997), 171–198 (`doi:10.1006/jcta.1996.2760`), constructed a triangle-free graph on $\mathbb{Z}^+$ containing no infinite independent Hindman set $\mathrm{FS}(A)$.

This PR:
1. Updates the docstring and bibliographic references in `FormalConjectures/ErdosProblems/895.lean` to cite Łuczak–Rödl–Schoen (1998), Gunderson et al. (2003), and Deuber–Gunderson–Hindman–Strauss (1997), explicitly distinguishing the proved finite-dimensional theorem from the disproved infinite-dimensional variant.
2. Updates `erdos_895.variants.hindman` from `@[category research open]` to `@[category research solved]` and notes both the prior LeftToSolve Lean 4 formalization (`lefttosolve2/open-math-agents` PR #3096, `DavidLi-Waibibabo`, 2026-11-27) and our independent modular Palomar-ready Lean 4 formalization (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`, verified with `lean4checker --fresh` and cross-environment `Challenge`/`Solution` comparator).

### Proposed Diff (`FormalConjectures/ErdosProblems/895.lean`)

```diff
 *References:*
 - [erdosproblems.com/895](https://www.erdosproblems.com/895)
 - [Er95d] Erdős, Paul, *On some problems in combinatorial set theory*. Publ. Inst. Math.
   (Beograd) (N.S.) (1995), 61-65.
+- [DGHS97] Deuber, W. A., Gunderson, D. S., Hindman, N., and Strauss, D., *Independent finite
+  sums for $K_m$-free graphs*. J. Combin. Theory Ser. A 78(2) (1997), 171-198.
+- [LRS98] Łuczak, T., Rödl, V., and Schoen, T., *Independent finite sums in graphs defined on
+  the natural numbers*. Discrete Mathematics 181 (1998), 289-294.
+- [GLPR03] Gunderson, D. S., Leader, I., Prömel, H. J., and Rödl, V., *Independent Deuber sets
+  in graphs on the natural numbers*. J. Combin. Theory Ser. A 103(2) (2003), 305-322.
 -/
```

```diff
 /--
 Hajnal thought that there is in fact an independent set which is a Hindman set - that is, an
 independent set of the shape
 $$\left\{ \sum_{i\in S}a_i : S\subseteq \{1,\ldots,k\}\right\}$$
 for some $a_1,\ldots,a_k$ (provided $n$ is sufficiently large depending on $k$).

-The general question of an independent Hindman set remains open. Here the $a_i$ are taken to be
-distinct positive integers and $S$ ranges over the nonempty subsets of $\{1,\ldots,k\}$.
+The arbitrary finite-dimensional theorem stated below was proved in greater generality (for all
+$K_m$-free graphs, $m \ge 3$) by Łuczak, Rödl, and Schoen [LRS98, Theorem 5] (corroborated in
+[GLPR03, Section 2]). By contrast, the infinite-dimensional variant (requiring an infinite set
+$A \subseteq \mathbb{Z}^+$ with $\mathrm{FS}(A)$ independent) is false for triangle-free graphs
+[DGHS97]. Here the $a_i$ are taken to be distinct positive integers and $S$ ranges over the
+nonempty subsets of $\{1,\ldots,k\}$.
 -/
-@[category research open, question, AMS 5]
+@[category research solved, question, AMS 5, formal_proof using lean4 at
+  "<PUBLIC_PROOF_URL_OR_PALOMAR_LINK>"]
 theorem erdos_895.variants.hindman :
```

### Note on Toolchain Version
The linked standalone formalization is verified under Lean `v4.28.0` / Mathlib `v4.28.0` (`lean4checker --fresh`, standard axioms only) and uses the identical statement type as `FormalConjectures/ErdosProblems/895.lean`. If maintainers prefer a Palomar URI to satisfy `linter.style.formal_proof_palomar`, the Palomar record URL will be substituted once indexed.
