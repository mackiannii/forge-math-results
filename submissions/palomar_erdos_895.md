# Staged Palomar Submission: Erdős Problem #895 (Independent Rediscovery & Complete Lean 4 Formalization)

> **STAGED — NOT SUBMITTED.** Prepared strictly per `https://palomar-registry.org/how-to-submit` and `PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md`.

## Exact Palomar Intake Parameters

- **Submission Portal:** `https://submit.palomar-registry.org/`
- **Repository:** `mackiannii/forge-math-results` (`https://github.com/mackiannii/forge-math-results`)
- **Commit (40-char SHA):** `<COMMIT_SHA>` (obtain via `git rev-parse HEAD` after pushing)
- **Project Path:** `results/erdos-895-hindman-formalization`
- **Comparator Config Path:** `results/erdos-895-hindman-formalization/comparator.json`
- **Metadata Path:** `results/erdos-895-hindman-formalization/formalization.yaml`
- **Authorization Relationship:** `I am a responsible author or maintainer`
- **Lean Toolchain:** `leanprover/lean4:v4.28.0` (pinned stock Mathlib `v4.28.0`, rev `8f9d9cff6bd728b17a24e163c9402775d9e6a365`)
- **Lean Module System Compliance (`PalomarPolicy` §2.1):** Every regular committed `.lean` file in the repository begins with `module`; `Challenge.lean` is `47` lines with **1** compared declaration (eligible for Palomar inline Verso display!).

## Declared Theorem Checked by Comparator

1. `Erdos895.erdos_895.variants.hindman`

- **Permitted Axioms:** `["propext", "Quot.sound", "Classical.choice"]`
- **Unresolved `sorry` count in `Solution` & supporting modules:** `0`

## Explicit Epistemic Attribution

Published strictly as an **independent rediscovery & complete unconditional Lean 4 formalization** of `Erdos895.erdos_895.variants.hindman`, explicitly crediting:
- **Mathematical prior art:** T. Łuczak, V. Rödl, and T. Schoen (*Discrete Mathematics* 181, 1998, 289–294, Theorem 5 — strictly stronger $K_m$-free theorem for all $m \ge 3$); D. S. Gunderson, I. Leader, H. J. Prömel, and V. Rödl (*JCTA* 103(2), 2003, 305–322, §2); W. A. Deuber, D. S. Gunderson, N. Hindman, and D. Strauss (*JCTA* 78(2), 1997, 171–198 — disproving the infinite-dimensional variant).
- **Formalization prior art:** `lefttosolve2/open-math-agents` PR #3096 (`proofs/Erdos895.erdos_895.variants.hindman.lean`, handle `DavidLi-Waibibabo`, merged `2026-11-27`), `plby/lean-proofs` (`Erdos895.lean`, base $k=2$ case $n \ge 18$), and `Mathlib.Combinatorics.Hindman` (1-dimensional Hindman's theorem).

## Step-by-Step Submission Procedure (After Human Approval)

1. Push public `https://github.com/mackiannii/forge-math-results`.
2. Run `.github/workflows/palomar-preflight.yml` (`palomar-preflight-erdos-895` job).
3. Submit at `https://submit.palomar-registry.org/` using `mackiannii/forge-math-results`, exact 40-char SHA, and the paths above.
4. Once registered, place the resulting `PALOMAR-YYYY-MM-DD-NNNNNN` URL into `submissions/formal_conjectures_pr_erdos_895.md` so `FormalConjectures` linter `linter.style.formal_proof_palomar` passes cleanly!
