# AI Contribution, Human Oversight, and Authorship Disclosure

## Responsible Human Author & Maintainer

- **Mack Ianni** — problem direction, mathematical verification standards, prior-art / epistemic review, repository curation, and final editorial approval of all public statements, formalizations, and submissions.

## Role of AI Systems

The Lean 4 formalizations, exact computational search scripts used during discovery, and initial drafts of mathematical expositions in this repository were produced using an automated AI-assisted mathematical discovery and formal-verification workflow operating under human direction, with frontier large language models and Lean 4 kernel checking:

1. **Result 1 (`results/allagan-2026-lemma79-sharpness`):**
   - **Discovery:** AI-assisted mathematical analysis and exact rational subset enumeration identified the $10$-list self-dual $1$-factorization construction $\mathcal{A}_{10}$ attaining the exact Lemma 7.9 lower bound $3/5$ at $s = d = 3$ (building on prior refutation of Conjecture 8.3 at ratio $5/8$ by the Omega Institute, PR #38249), along with the $d \le 2$ proof and Steiner-system obstruction analysis for $s \in \{4, 5\}$.
   - **Formalization:** AI-assisted proof synthesis generated the standalone Lean 4.28.0 proof in `Solution.lean`.
   - **Verification & Audit:** Independently verified by the Lean 4.28.0 kernel, `lean4checker --fresh`, cross-environment Challenge/Solution comparator checks, and transitive axiom auditing (`[propext, Classical.choice, Quot.sound]`).

2. **Standalone Library (`results/milliken-taylor-lean4`):**
   - **Prior Art:** Classical Infinite Milliken–Taylor Theorem (K. R. Milliken 1975; A. D. Taylor 1976); builds on Mathlib's compact-semigroup idempotent-ultrafilter infrastructure (`Mathlib.Combinatorics.Hindman`).
   - **Formalization & Audit:** AI-assisted formalization (with human-directed Step 3 proof compression) of the canonical and relative block-refinement forms (`MillikenTaylor.milliken_taylor_canonical`, `MillikenTaylor.milliken_taylor`). The current package targets pinned **Lean 4.36.0** / **Mathlib `v4.36.0`** and is verified via cross-environment Challenge/Solution comparator auditing, transitive axiom inspection, and the Palomar verification workflow (Comparator + `lean4export` + NanoDa). An earlier historical revision of this library was verified under Lean 4.28.0 with `lean4checker --fresh`.

3. **Result 2 (`results/erdos-895-hindman-formalization`):**
   - **Prior Art:** Published strictly as an **independent rediscovery & modular Lean 4 formalization**. The mathematical theorem was proved in strictly greater generality (for all $K_m$-free graphs, $m \ge 3$) by T. Łuczak, V. Rödl, and T. Schoen (*Discrete Mathematics* 181, 1998, 289–294, Theorem 5), and corroborated by D. S. Gunderson, I. Leader, H. J. Prömel, and V. Rödl (*J. Combin. Theory Ser. A* 103(2), 2003, 305–322, Section 2). A prior Lean 4 formalization of `Erdos895.erdos_895.variants.hindman` was merged in `lefttosolve2/open-math-agents` (PR #3096, `DavidLi-Waibibabo`, 2026-11-27), and the base $k = 2$ case was formalized in `plby/lean-proofs`. No claim of original mathematical discovery or first formalization is made.
   - **Formalization & Audit:** AI-assisted proof engineering synthesized the standalone modular Lean 4.28.0 proof across `MillikenTaylor.lean`, `TriangleGadget.lean`, `Compactness.lean`, and `Solution.lean` (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`), verified by Lean 4.28.0, `lean4checker --fresh`, and cross-environment Challenge/Solution comparator checks.

## Verification Standard & Epistemic Boundaries

- **Formal soundness** of all Lean 4 claims depends solely on each package's pinned Lean 4 kernel and stock Mathlib release (`v4.36.0` for `results/milliken-taylor-lean4`, whose earlier `v4.28.0` verification is historical; `v4.28.0` for the remaining Lean packages), together with the three standard axioms `propext`, `Classical.choice`, and `Quot.sound` — never on trust in any AI model.
- **Statement fidelity and mathematical novelty** require human mathematical review. Every formal statement in `Challenge.lean` is kept concise and self-contained for direct human inspection, and every `LITERATURE_AUDIT.md` documents the exact scope and limitations of automated prior-art searches.
- **Private Infrastructure Exclusion:** The proprietary orchestration harness used during research is **not** part of this repository. Only standalone, self-contained, zero-leak Lean 4 proofs, manuscripts, metadata, and verification scripts are published here.
