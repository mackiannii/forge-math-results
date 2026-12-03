# Staged Palomar Submission: Standalone Infinite Milliken–Taylor Theorem in Lean 4

> **STAGED — NOT SUBMITTED.** Prepared strictly per `https://palomar-registry.org/how-to-submit` and `PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md`.

## Exact Palomar Intake Parameters

- **Submission Portal:** `https://submit.palomar-registry.org/`
- **Repository:** `mackiannii/forge-math-results` (`https://github.com/mackiannii/forge-math-results`)
- **Commit (40-char SHA):** `<COMMIT_SHA>` (obtain via `git rev-parse HEAD` after pushing)
- **Project Path:** `results/milliken-taylor-lean4`
- **Comparator Config Path:** `results/milliken-taylor-lean4/comparator.json`
- **Metadata Path:** `results/milliken-taylor-lean4/formalization.yaml`
- **Authorization Relationship:** `I am a responsible author or maintainer`
- **Lean Toolchain:** `leanprover/lean4:v4.36.0` (pinned stock Mathlib `v4.36.0`, rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; an earlier historical revision was verified under Lean `v4.28.0`)
- **Lean Module System Compliance (`PalomarPolicy` §2.1):** Every regular committed `.lean` file in the repository begins with `module`; `Challenge.lean` is `< 65` lines (`< 100` lines / `< 32` KiB).

## Declared Theorems Checked by Comparator

1. `MillikenTaylor.milliken_taylor_canonical`
2. `MillikenTaylor.milliken_taylor`

- **Permitted Axioms:** `["propext", "Quot.sound", "Classical.choice"]`
- **Unresolved `sorry` count in `Solution`:** `0`

## Step-by-Step Submission Procedure (After Human Approval)

1. Push public `https://github.com/mackiannii/forge-math-results`.
2. Run `.github/workflows/palomar-preflight.yml` (`palomar-preflight-milliken-taylor` job, pinned to `PalomarSubmission` SHA `351a8fde2398f75215fc3e4ada37061d0ef4f151`).
3. Submit at `https://submit.palomar-registry.org/` using `mackiannii/forge-math-results`, exact 40-char SHA, and the paths above.
4. Inspect the automated Comparator + NanoDa + editorial fidelity report before consenting to registration.
