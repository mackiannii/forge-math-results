# Staged Palomar Submission: Exact Optimal Weighted Adjunction Constant `d / (s + d - 1)` (`1 ≤ d ≤ s`)

> **STAGED — NOT SUBMITTED.** Prepared strictly per `https://palomar-registry.org/how-to-submit` and `PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md`.

## Exact Palomar Intake Parameters

- **Submission Portal:** `https://submit.palomar-registry.org/`
- **Repository:** `mackiannii/forge-math-results` (`https://github.com/mackiannii/forge-math-results`)
- **Commit (40-char SHA):** `<COMMIT_SHA>` (obtain via `git rev-parse HEAD` after pushing)
- **Project Path:** `results/general-sharp-adjunction`
- **Comparator Config Path:** `results/general-sharp-adjunction/comparator.json`
- **Metadata Path:** `results/general-sharp-adjunction/formalization.yaml`
- **Authorization Relationship:** `I am a responsible author or maintainer`
- **Lean Toolchain:** `leanprover/lean4:v4.28.0` (pinned stock Mathlib `v4.28.0`, rev `8f9d9cff6bd728b17a24e163c9402775d9e6a365`)
- **Lean Module System Compliance (`PalomarPolicy` §2.1):** Every committed `.lean` file begins with `module` (`public import`, `@[expose] public section`), `< 10,000` lines; `Challenge.lean` is `< 120` lines.

## Declared Theorems Checked by Comparator

1. `Sharp.factor_dichotomy` (unconditional)
2. `Sharp.theorem_from_GKLO` (explicit premise: `Sharp.Tile.CompleteDesignExistence`, GKLO 2023 *Mem. AMS* 284, Thm 1.1)
3. `Sharp.indexed_counterexamples` (explicit premise: `Sharp.Tile.CompleteDesignExistence`)
4. `Sharp.exponential_bound_iff` (explicit premises: `Sharp.Tile.CompleteDesignExistence` + Allagan et al. Lemma 7.9)
5. `Sharp.best_constant` (explicit premises: `Sharp.Tile.CompleteDesignExistence` + Allagan et al. Lemma 7.9)

- **Permitted Axioms:** `["propext", "Quot.sound", "Classical.choice"]`
- **Custom Axioms:** `0` (all external mathematical theorems passed explicitly as Lean theorem hypotheses)
- **Unresolved `sorry` count in `Solution`:** `0`

## Explicit Disclosure of Published Unformalized Premises

- `Sharp.Tile.CompleteDesignExistence`: Complete-host, multiplicity-one case of Glock, Kühn, Lo, and Osthus, *The Existence of Designs via Iterative Absorption: Hypergraph F-Designs for Arbitrary F*, *Memoirs of the AMS* 284 (2023), no. 1406, Theorem 1.1 (`arXiv:1611.06827`).
- `lower : Sharp.BoundAt s d (d / (s + d - 1))`: Allagan et al., `arXiv:2612.00371v1`, Lemma 7.9.
