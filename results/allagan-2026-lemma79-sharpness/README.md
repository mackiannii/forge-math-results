# Exact `3/5` Sharpness of Allagan et al. Lemma 7.9 at `s = d = 3`

## Exact Claim & Prior-Art Boundary

- **Proved & Kernel-Verified Result:** On `Fin 7` ($D = \{0,1,2\} \sqcup E = \{3,4,5,6\}$), the self-dual $10$-list $3$-uniform intersecting family
  $$\mathcal{A}_{10} = \binom{E}{3} \cup \bigl\{\{0,3,4\},\, \{0,5,6\},\, \{1,3,5\},\, \{1,4,6\},\, \{2,3,6\},\, \{2,4,5\}\bigr\}$$
  satisfies $W_3(\mathcal{A}_{10}) = 10/27$, $W_3(\mathcal{A}_{10}^+) = 2/9$, and exact ratio $W_3(\mathcal{A}_{10}^+) / W_3(\mathcal{A}_{10}) = 3/5$, proving **exact tightness of Lemma 7.9** ($t/(1 + t - 1/s) = 3/5$ at $s = d = 3$) of Allagan et al. (`arXiv:2612.00371v1`).
- **Explicit Prior-Art Credit:** Conjecture 8.3 (*Sharp adjunction*, proposing factor $1 - e^{-t}$) was **previously refuted** by the Omega Institute (`trureturing` PR #38249, ratio `5/8 = 0.625` at $s = d = 3$). Our theorem `refutes_sharp_adjunction_conjecture` is a direct corollary of the `3/5` sharpness witness and does not claim priority for the refutation of Conjecture 8.3.
- **Limitations:** The general proof of Lemma 7.9, Proposition 1 ($d \le 2$), and the Steiner-system obstruction for $s \in \{4, 5\}$ are presented in [`MANUSCRIPT.md`](MANUSCRIPT.md) / [`MANUSCRIPT.tex`](MANUSCRIPT.tex) and are not formalized in Lean; the optimal overlapping adjunction ratio for $s \ge 4$, $d \ge 3$ remains open.

## Files

- [`Challenge.lean`](Challenge.lean) — Clean stock-Mathlib statement of the problem and target theorems (`sorry` placeholders only).
- [`Solution.lean`](Solution.lean) — Complete standalone Lean 4.28.0 proof (`0 sorry`, standard axioms only).
- [`comparator.json`](comparator.json) — Palomar / `leanprover/comparator` configuration.
- [`formalization.yaml`](formalization.yaml) — Palomar-compliant `v0.4` metadata.
- [`MANUSCRIPT.md`](MANUSCRIPT.md) & [`MANUSCRIPT.tex`](MANUSCRIPT.tex) — Concise mathematical note.
- [`LITERATURE_AUDIT.md`](LITERATURE_AUDIT.md) — Multi-venue novelty search record and remaining uncertainty.
- [`VERIFICATION_REPORT.md`](VERIFICATION_REPORT.md) — Fresh kernel replay, comparator, axiom audit, and SHA-256 checksums.
- [`verify.sh`](verify.sh) — Reproducible verification script.

## Reproducible Verification

```bash
bash verify.sh
```
