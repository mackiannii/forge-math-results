# forge-math-results

Clean, standalone, independently kernel-verified Lean 4 mathematical results, manuscripts, prior-art audits, and Palomar-ready verification packages.

All Lean 4 packages in this repository:
- Target pinned stock **Lean `v4.28.0`** and stock **Mathlib `v4.28.0`** (`rev: 8f9d9cff6bd728b17a24e163c9402775d9e6a365`);
- Use Lean's **`module` system** on every committed `.lean` file in compliance with `PalomarRegistry/PalomarPolicy` (`CONTRIBUTING.md` §2.1);
- Depend solely on the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with **zero `sorry`/`admit`/`native_decide`** in any proof module;
- Pass cross-environment `Challenge` vs. `Solution` statement verification and independent `lean4checker --fresh` kernel replay.

See [`AI_DISCLOSURE.md`](AI_DISCLOSURE.md) for transparent AI-contribution, human-oversight, and authorship disclosure.

---

## Summary of Results, Exact Claims & Limitations

| Package | Directory | Exact Supported Claim | Prior-Art Status & Limitations | Verification |
| --- | --- | --- | --- | --- |
| **1. Sharp Adjunction (`s = d = 3`)** | [`results/allagan-2026-lemma79-sharpness`](results/allagan-2026-lemma79-sharpness/) | Explicit self-dual $10$-list $3$-uniform intersecting family $\mathcal{A}_{10}$ on `Fin 7` (from $\binom{E}{3}$ and the $1$-factorization of $K_4$) attaining $W_3(\mathcal{A}_{10}) = 10/27$, $W_3(\mathcal{A}_{10}^+) = 2/9$, and **exact ratio `3/5`**, proving exact sharpness of Lemma 7.9 of Allagan et al. (`arXiv:2612.00371v1`) at $s = d = 3$. | **Conjecture 8.3 refutation is prior art** (Omega Institute, `trureturing` PR #38249, ratio `5/8`). Exact `3/5` tightness of Lemma 7.9 appears new (subject to author review; see [`LITERATURE_AUDIT.md`](results/allagan-2026-lemma79-sharpness/LITERATURE_AUDIT.md)). Optimal ratio for $s \ge 4$, $d \ge 3$ remains open. | Lean 4.28.0 + Comparator + `lean4checker --fresh` |
| **2. Infinite Milliken–Taylor (Standalone Library)** | [`results/milliken-taylor-lean4`](results/milliken-taylor-lean4/) | Standalone, reusable Lean 4.28.0 formalization of the Infinite Milliken–Taylor Theorem (Milliken 1975; Taylor 1976) in both canonical (`MillikenTaylor.milliken_taylor_canonical`) and relative block-subsequence (`MillikenTaylor.milliken_taylor`) forms via Galvin–Glazer idempotent ultrafilters on $(\mathrm{Finset}\, \mathbb{N}, \cup)$. | Classical theorem (1975/1976). Builds on `Mathlib.Combinatorics.Hindman` (1-dimensional Hindman's theorem) to supply arbitrary $r$-dimensional Milliken–Taylor not present in stock Mathlib `v4.28.0`. | Lean 4.28.0 + Comparator + `lean4checker --fresh` |
| **3. Erdős #895 (Independent Rediscovery & Formalization)** | [`results/erdos-895-hindman-formalization`](results/erdos-895-hindman-formalization/) | Independent, modular, unconditional Lean 4.28.0 formalization of `Erdos895.erdos_895.variants.hindman` (matching `google-deepmind/formal-conjectures`), combining `MillikenTaylor`, a recursive closed-form transitive-triangle gadget, and Tychonoff compactness. | **Published strictly as an independent rediscovery & formalization — NOT novel mathematics or first formalization.** Mathematical prior art: Łuczak–Rödl–Schoen (1998, *Discrete Math.* 181:289–294, Thm 5, strictly stronger $K_m$-free for all $m \ge 3$); Gunderson et al. (2003, *JCTA* 103:305–322, §2); Deuber et al. (1997, *JCTA* 78:171–198, disproving the infinite variant). Formalization prior art: `lefttosolve2/open-math-agents` PR #3096 (`DavidLi-Waibibabo`, 2026-11-27), `plby/lean-proofs` (base $k=2$ case), and `Mathlib.Combinatorics.Hindman`. | Lean 4.28.0 + Comparator + `lean4checker --fresh` |

---

## Reproducible Verification

Prerequisites:
- [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.28.0`)
- [`lean4checker`](https://github.com/leanprover/lean4checker) built for Lean `v4.28.0` in `PATH` (or set `LEAN4CHECKER_BIN=/path/to/lean4checker`)
- Python 3.10+ (optional: `pyyaml` and `jsonschema` for `formalization.yaml` schema validation)

Verify all packages end-to-end from a clean clone:

```bash
bash scripts/verify_all.sh
```

Or verify an individual package:

```bash
bash results/allagan-2026-lemma79-sharpness/verify.sh
bash results/milliken-taylor-lean4/verify.sh
bash results/erdos-895-hindman-formalization/verify.sh
```

## Palomar Registry Preflight

`.github/workflows/palomar-preflight.yml` invokes `PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml@351a8fde2398f75215fc3e4ada37061d0ef4f151` (`mode: full`, `execution_profile: palomar-standard-v1`) on demand via `workflow_dispatch` for all three packages.

## Staged Submissions

Draft registry dossiers, `google-deepmind/formal-conjectures` PR, `erdosproblems.com/895` correction, and correspondence with Julian Allagan et al. are staged in [`submissions/`](submissions/) awaiting approval before external release.

## License

Apache License 2.0 (see [`LICENSE`](LICENSE)).
