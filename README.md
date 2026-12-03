# forge-math-results

Clean, standalone, independently kernel-verified Lean 4 mathematical results, manuscripts, prior-art audits, and Palomar-ready verification packages.

All Lean 4 packages in this repository:
- Target pinned stock Lean 4 and stock Mathlib (`leanprover/lean4:v4.36.0` / Mathlib `v4.36.0` `rev: fc4f59e577feb1a4956671bc04ac18aaaf8cd842` for `results/milliken-taylor-lean4`, upgraded from an earlier historical `v4.28.0` verification; `leanprover/lean4:v4.28.0` / Mathlib `v4.28.0` `rev: 8f9d9cff6bd728b17a24e163c9402775d9e6a365` for all other Lean packages);
- Use Lean's **`module` system** on every committed `.lean` file in compliance with `PalomarRegistry/PalomarPolicy` (`CONTRIBUTING.md` §2.1);
- Depend solely on the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with **zero `sorry`/`admit`/`native_decide`** in any proof module;
- Pass cross-environment `Challenge` vs. `Solution` statement verification and independent `lean4checker --fresh` kernel replay.

See [`AI_DISCLOSURE.md`](AI_DISCLOSURE.md) for transparent AI-contribution, human-oversight, and authorship disclosure.

---

## Summary of Results, Exact Claims & Limitations

| Package | Directory | Exact Supported Claim | Prior-Art Status, Dependencies & Limitations | Verification |
| --- | --- | --- | --- | --- |
| **1. General Sharp Adjunction (`1 ≤ d ≤ s`)** | [`results/general-sharp-adjunction`](results/general-sharp-adjunction/) | Proves that the exact optimal weighted hitting-set adjunction constant is $d/(s+d-1)$ for every integer pair $1 \le d \le s$, together with the complete validity classification of Allagan et al. (`arXiv:2612.00371v1`) Conjecture 8.3: `BoundAt s d (1 - exp(-d/s)) ↔ d ≤ 2` (`Sharp.factor_dichotomy`, `Sharp.theorem_from_GKLO`, `Sharp.indexed_counterexamples`, `Sharp.exponential_bound_iff`, `Sharp.best_constant`), plus [`manuscript.tex`](results/general-sharp-adjunction/manuscript.tex) and [`structure/`](results/general-sharp-adjunction/structure/README.md) structural companion proofs. | **Zero custom axioms; explicit published unformalized premises passed as theorem hypotheses:** (1) `Sharp.Tile.CompleteDesignExistence` (complete-host, multiplicity-one case of Glock–Kühn–Lo–Osthus, *Mem. AMS* 284 (2023), Thm 1.1); (2) `lower : Sharp.BoundAt s d (d / (s + d - 1))` (Allagan et al., Lemma 7.9, proved unconditionally in [`results/extremizer-rigidity`](results/extremizer-rigidity/)). Credits Omega Institute (`trureturing` PR #38249, `5/8` at $s = d = 3$) as first refutation of Conjecture 8.3. | Lean 4.28.0 + Comparator (`5/5 EXACT`) + `lean4checker --fresh` |
| **2. Infinite Geometric Extremizers (`17^m + 1`, Unconditional)** | [`results/infinite-geometric-extremizers`](results/infinite-geometric-extremizers/) | Explicit unconditional projective-line construction on $\mathbb{P}^1(\mathbb{F}_{17^m})$ (`17^m + 1` exterior points for every $m \ge 1$) attaining exact ratio $d/(d+3)$ for $d \in \{2,3,4\}$ — in particular **exact `4/7` for infinitely many $m \ge 1$** (`exists_sharp_width_four_projective_line`, `exists_exact_4_7_family`, `refutes_conjecture_8_3_width_four_infinitely_many`). | **Unconditional (zero external mathematical hypotheses, zero custom axioms).** Proves sharp 3-transitivity of $\mathrm{PGL}_2(\mathbb{F}_{17^m})$, Steiner 3-design $S(3,18,17^m+1)$, and `7`-STS(9) two-half template from first principles. | Lean 4.28.0 + Comparator (`3/3 EXACT`) + `lean4checker --fresh` |
| **3. Extremizer Rigidity & Lemma 7.9 (Unconditional)** | [`results/extremizer-rigidity`](results/extremizer-rigidity/) | Complete unconditional Lean 4 formalization of Allagan et al. Theorem 2.2 eq. (4) & Lemma 7.9 (`lemma79_lower_bound`), instance-wise local-exchange equality IFF (`equality_iff_local_exchange`), minimum exterior palette `|E| ≥ s + d - 2`, exact Steiner-partition IFF (`minimum_palette_iff_steiner_partition`), and arithmetic prime obstruction (`steiner_minimum_palette_forces_prime`, `composite_palette_strict_lower_bound`, `equality_palette_ge_7_at_4_4`). | **Unconditional (zero external mathematical hypotheses, zero custom axioms).** Proves Lemma 7.9 from first principles and characterizes equality on minimum palettes via partitions into Steiner systems $S(s-2,s-1,2s-2)$. | Lean 4.28.0 + Comparator (`9/9 EXACT`) + `lean4checker --fresh` |
| **4. Sharp Adjunction (`s = d = 3`, Unconditional)** | [`results/allagan-2026-lemma79-sharpness`](results/allagan-2026-lemma79-sharpness/) | Explicit unconditional self-dual $10$-list $3$-uniform intersecting family $\mathcal{A}_{10}$ on `Fin 7` (from $\binom{E}{3}$ and the $1$-factorization of $K_4$) attaining $W_3(\mathcal{A}_{10}) = 10/27$, $W_3(\mathcal{A}_{10}^+) = 2/9$, and **exact ratio `3/5`**, proving unconditional exact sharpness of Lemma 7.9 of Allagan et al. (`arXiv:2612.00371v1`) at $s = d = 3$. | **Unconditional (zero external mathematical hypotheses).** **Conjecture 8.3 refutation is prior art** (Omega Institute, `trureturing` PR #38249, ratio `5/8`). Exact `3/5` tightness of Lemma 7.9 appears new (subject to author review; see [`LITERATURE_AUDIT.md`](results/allagan-2026-lemma79-sharpness/LITERATURE_AUDIT.md)). | Lean 4.28.0 + Comparator (`4/4 EXACT`) + `lean4checker --fresh` |
| **5. Infinite Milliken–Taylor (Standalone Library)** | [`results/milliken-taylor-lean4`](results/milliken-taylor-lean4/) | Standalone, reusable Lean 4 formalization of the Infinite Milliken–Taylor Theorem (Milliken 1975; Taylor 1976) in both canonical (`MillikenTaylor.milliken_taylor_canonical`) and relative block-subsequence (`MillikenTaylor.milliken_taylor`) forms via Galvin–Glazer idempotent ultrafilters on $(\mathrm{Finset}\, \mathbb{N}, \cup)$. | Classical theorem (1975/1976); **unconditional**. Builds on `Mathlib.Combinatorics.Hindman` (1-dimensional Hindman's theorem) to supply arbitrary $r$-dimensional Milliken–Taylor not present in stock Mathlib. | Lean 4.36.0 + Comparator (`2/2 EXACT`) + Palomar Preflight |
| **6. Schrijver SDP Critical Supports (Unconditional)** | [`results/schrijver-sdp-critical-support`](results/schrijver-sdp-critical-support/) | Unconditional Lean 4.28.0 proof of `SchrijverCritical.verified_disproof : ¬ TargetConjecture` (refuting Chung–Richardson Conjecture 5.7 / Liu–Yuan Conjecture 2.8 via a **6-vertex, 10-edge** witness), `SchrijverCritical.verified_partial`, `SchrijverCritical.cp_optimal_eq_13_14` (necessary equality $X_{13} = X_{14}$ for completely positive optimal matrices, violated by $1/24 \ne 1/12$), and `SchrijverCritical.family_obstruction` (**infinite family**: every 3-colorable graph containing the 10-edge witness as a subgraph admits an optimal Schrijver SDP matrix with no $\sigma$-critical-support convex decomposition). | **Original disproof is prior art** (Liu & Yuan, `arXiv:2612.01591v1`, Theorem 2.9: 6 vertices, 12 edges). Lean-verified theorems establish the tighter 10-edge witness and infinite 3-colorable obstruction family unconditionally. Separately includes an integer-checked 6-vertex, 9-edge Gram certificate (`nine_edge_certificate.py`) and written $\le 5$-vertex minimality proof (not Lean-formalized; minimum edge count remains open). | Lean 4.28.0 + Comparator (`4/4 EXACT`) + `lean4checker --fresh` |
| **7. Erdős #600 Consecutive-Interval Gaps & Structural Reductions (Unconditional)** | [`results/erdos-600-consecutive-intervals`](results/erdos-600-consecutive-intervals/) | Unconditional Lean 4.28.0 / Mathlib v4.28.0 proof of 8 theorems in `namespace Erdos600Intervals`: exact threshold equivalence (`e_eq_sInf_erdos600Prop`), finite double-counting partial duplication-and-repair (`partial_duplication_repair`, sharpened $C_r = 2 + (4 + 8(r-1))\binom{r-1}{2}$), Ruzsa–Szemerédi upper bound (`density_tendsto_zero`) and Behrend lower bound with constant $4$ (`density_behrend_lower_bound`), near-quadratic consecutive-interval gaps (`consecutive_interval_gap`: $e(m,r+1)-e(m,r) \ge m^2 \exp(-(4+\varepsilon)\sqrt{\log m})$ on arbitrarily large intervals $[x, x + c x / (\log x)^{1+\eta}]$), weighted relative divergence (`weighted_relative_divergence`), and two structural reductions (`structural_reduction_vertex_deletion`, `structural_reduction_far_pair`). | **Unconditional (zero external mathematical hypotheses, zero custom axioms).** **Partial progress only — does NOT resolve Erdős #600 Part (i) ($e(n,r+1)-e(n,r) \to \infty$ for all $n$) or Part (ii) ($e(n,r+1)/e(n,r) \to 1$)**, which remain open. Uses stock Mathlib `SimpleGraph.triangle_removal` (Ruzsa–Szemerédi 1978) and `ruzsaSzemerediNumberNat_asymptotic_lower_bound` (Behrend 1946). | Lean 4.28.0 + Comparator (`8/8 EXACT`) + `lean4checker --fresh` |
| **8. Erdős #600(ii) Induced-Matching Framework & Disproof Criterion (Unconditional)** | [`results/erdos-600-induced-matching`](results/erdos-600-induced-matching/) | Unconditional Lean 4.28.0 / Mathlib v4.28.0 proof of 9 theorems in `namespace Erdos600InducedMatching`: exact threshold equivalence (`e_eq_sInf_erdos600Prop`), Ruzsa–Szemerédi upper bound (`density_tendsto_zero`), canonical neighborhood induced-matching partition (`canonical_matching_is_induced_and_disjoint`), induced-matching vertex-extension construction and exact edge count `|E(G)| + 2 ∑ |M_i|` (`induced_matching_extension_admissible_and_card`, `F3_ge_of_induced_matchings`), existence of infinitely many tail-density record orders (`exists_infinitely_many_tail_record_orders`), exact and proportional Part (ii) disproof criteria (`induced_matching_disproves_part_ii`, `induced_matching_proportional_disproof`), and contrapositive canonical degree bound (`part_ii_implies_canonical_degree_bound`). | **Unconditional (zero external mathematical hypotheses, zero custom axioms).** **Framework / conditional disproof criterion only — does NOT resolve Erdős #600 Part (i) or Part (ii)**, which remain open. Establishes the exact quantitative criterion and contrapositive degree rigidity at tail-density record orders. | Lean 4.28.0 + Comparator (`9/9 EXACT`) + `lean4checker --fresh` |
| **9. Erdős #895 (Independent Rediscovery & Formalization)** | [`results/erdos-895-hindman-formalization`](results/erdos-895-hindman-formalization/) | Independent, modular, unconditional Lean 4.28.0 formalization of `Erdos895.erdos_895.variants.hindman` (matching `google-deepmind/formal-conjectures`), combining `MillikenTaylor`, a recursive closed-form transitive-triangle gadget, and Tychonoff compactness. | **Published strictly as an independent rediscovery & formalization — NOT novel mathematics or first formalization.** Mathematical prior art: Łuczak–Rödl–Schoen (1998, *Discrete Math.* 181:289–294, Thm 5, strictly stronger $K_m$-free for all $m \ge 3$); Gunderson et al. (2003, *JCTA* 103:305–322, §2); Deuber et al. (1997, *JCTA* 78:171–198, disproving the infinite variant). Formalization prior art: `lefttosolve2/open-math-agents` PR #3096 (`DavidLi-Waibibabo`, 2026-11-27), `plby/lean-proofs` (base $k=2$ case), and `Mathlib.Combinatorics.Hindman`. | Lean 4.28.0 + Comparator (`1/1 EXACT`) + `lean4checker --fresh` |

---

## Certified SAT/LRAT Combinatorial Certificates

| Package | Directory | Exact Supported Claim | Corpus, Proofs & Reproducibility | Verification |
| --- | --- | --- | --- | --- |
| **Extremizer Complexity & Exact SAT/LRAT Certification** | [`certificates/extremizer-complexity-lrat`](certificates/extremizer-complexity-lrat/) | Proves exact palette and minimum-palette list counts **$N(3, 2) = 8$ ($L = 24$ at $n_E = 8$)** and **$N(4, 2) = 7$ ($L = 35$ at $n_E = 7$, two disjoint Fano planes)**; certifies **$N(4, 4) \in [11, 18]$** (`751` LRAT proofs refuting $n_E = 10$: `37,794,627` additions, `3,110,868,933` LRAT hints, `261` unit-propagation-verified Cube-and-Conquer splits), **$N(4, 3) \in [10, 18]$**, **$N(5, 2) \in \{10, 11\}$**, and **$N(5, 5) \ge 9$**; proves the general elementary lower bound $L(s, d) \ge \max(2d + 1, d + \lceil N(s, d)/s \rceil)$ outside $(2, 2)$ and minimum-palette Steiner cases; and gives constant-list ($L = O(1)$) Conjecture 8.3 refutations covering $t \in (0, 1]$ (explicit non-GKLO bases on $(0.364221, 1]$, padded GKLO $(6, 3)$ on $(0, 0.5]$). | Accompanies [`results/general-sharp-adjunction`](results/general-sharp-adjunction/) and [`results/extremizer-rigidity`](results/extremizer-rigidity/). Git package contains mathematical encoding ([`ENCODING.md`](certificates/extremizer-complexity-lrat/ENCODING.md)), exact witnesses, pure-Python zero-trust LRAT verifier, `171` small/medium `.cnf/.lrat` pairs, and complete SHA-256 manifests (`1,903` files). Full `23.9 GB` (`4.57 GiB` compressed) LRAT corpus distributed in GitHub Release [`extremizer-complexity-lrat-v1`](https://github.com/mackiannii/forge-math-results/releases/tag/extremizer-complexity-lrat-v1). | Pure-Python `lrat_verify.py` + `audit_q7_tree.py` + 3 planted-corruption controls (`verify.sh`) |

---

## Reproducible Verification

Prerequisites:
- [elan](https://github.com/leanprover/elan) (automatically selects each package's pinned `lean-toolchain`: `v4.36.0` for `milliken-taylor-lean4`, `v4.28.0` for all other Lean packages)
- [`lean4checker`](https://github.com/leanprover/lean4checker) built for the matching Lean toolchain in `PATH` (or set `LEAN4CHECKER_BIN=/path/to/lean4checker`)
- Python 3.10+ (optional: `pyyaml` and `jsonschema` for `formalization.yaml` schema validation)

Verify all packages end-to-end from a clean clone:

```bash
bash scripts/verify_all.sh
```

Or verify an individual package:

```bash
bash results/general-sharp-adjunction/verify.sh
bash results/infinite-geometric-extremizers/verify.sh
bash results/extremizer-rigidity/verify.sh
bash results/allagan-2026-lemma79-sharpness/verify.sh
bash results/milliken-taylor-lean4/verify.sh
bash results/schrijver-sdp-critical-support/verify.sh
bash results/erdos-600-consecutive-intervals/verify.sh
bash results/erdos-600-induced-matching/verify.sh
bash results/erdos-895-hindman-formalization/verify.sh
```

Or verify the SAT/LRAT extremizer complexity certificate bundle (and optionally the full 23.9 GB GitHub Release corpus via `--full-corpus`):

```bash
bash certificates/extremizer-complexity-lrat/verify.sh
```

## Palomar Registry Preflight

`.github/workflows/palomar-preflight.yml` invokes `PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml@351a8fde2398f75215fc3e4ada37061d0ef4f151` (`mode: full`, `execution_profile: palomar-standard-v1`) on demand via `workflow_dispatch` for published packages.

## Staged Submissions

Draft registry dossiers, `google-deepmind/formal-conjectures` PR, `erdosproblems.com/895` correction, and correspondence with Julian Allagan et al. are staged in [`submissions/`](submissions/) awaiting approval before external release.

## License

Apache License 2.0 (see [`LICENSE`](LICENSE)).
