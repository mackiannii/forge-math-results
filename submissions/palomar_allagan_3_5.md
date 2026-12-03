# Staged Palomar Submission: Exact `3/5` Sharpness of Allagan et al. Lemma 7.9 (`s = d = 3`)

> **STAGED — NOT SUBMITTED.** Prepared strictly per `https://palomar-registry.org/how-to-submit` and `PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md`.

## Exact Palomar Intake Parameters

- **Submission Portal:** `https://submit.palomar-registry.org/`
- **Repository:** `mackiannii/forge-math-results` (`https://github.com/mackiannii/forge-math-results`)
- **Commit (40-char SHA):** `<COMMIT_SHA>` (obtain via `git rev-parse HEAD` after pushing)
- **Project Path:** `results/allagan-2026-lemma79-sharpness`
- **Comparator Config Path:** `results/allagan-2026-lemma79-sharpness/comparator.json`
- **Metadata Path:** `results/allagan-2026-lemma79-sharpness/formalization.yaml`
- **Authorization Relationship:** `I am a responsible author or maintainer`
- **Lean Toolchain:** `leanprover/lean4:v4.28.0` (pinned stock Mathlib `v4.28.0`, rev `8f9d9cff6bd728b17a24e163c9402775d9e6a365`)
- **Lean Module System Compliance (`PalomarPolicy` §2.1):** Every regular committed `.lean` file in the repository begins with `module` (`public import`, `@[expose] public section`), is `< 10,000` lines, and `Challenge.lean` is `103` lines (`< 1,000` lines and `< 32` KiB).

## Declared Theorems Checked by Comparator

1. `AllaganSharpness35.exact_sharpness_3_5`
2. `AllaganSharpness35.exists_exact_sharpness_3_5`
3. `AllaganSharpness35.allagan_sharpness_3_5`
4. `AllaganSharpness35.refutes_sharp_adjunction_conjecture`

- **Permitted Axioms:** `["propext", "Quot.sound", "Classical.choice"]`
- **Unresolved `sorry` count in `Solution`:** `0`

## Step-by-Step Submission Procedure (After Human Approval)

1. Create and push the public GitHub repository `https://github.com/mackiannii/forge-math-results` (`main` branch).
2. Trigger the pinned Palomar Preflight GitHub Actions workflow `.github/workflows/palomar-preflight.yml` (pinned to `PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml@351a8fde2398f75215fc3e4ada37061d0ef4f151`, `mode: full`, `execution_profile: palomar-standard-v1`) on the exact pushed commit SHA and confirm job `palomar-preflight-allagan-3-5` passes.
3. Submit at `https://submit.palomar-registry.org/` using `mackiannii/forge-math-results`, the exact 40-char commit SHA, and the paths listed above.
4. Review the automated Comparator + NanoDa + editorial fidelity report before granting final registration consent (which assigns a permanent `PALOMAR-YYYY-MM-DD-NNNNNN` identifier).
