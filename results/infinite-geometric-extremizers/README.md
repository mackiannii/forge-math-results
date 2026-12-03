# Infinite Families of Sharp Width-4 Projective-Line Extremizers

## Exact Claim & Attribution

- **Proved & Kernel-Verified Result:** For every integer $m \ge 1$ and every $d \in \{2, 3, 4\}$, there exist a finite color set $V$ of cardinality $|V| = 17^m + 1 + d$, a $4$-uniform indexed family $A$ of lists on $V$, and a $d$-element list $D$ attaining:
  $$W_4(A) > 0, \qquad \frac{W_4(D :: A)}{W_4(A)} = \frac{d}{d + 3},$$
  producing unbounded exterior palettes at each of the three sharp Lemma 7.9 ratios $2/5$, $1/2$, and $4/7$ from Allagan, Bobga, Pereyra, Ngwane, and Gao (*Beyond the First Two Choice-Number Thresholds of Complete Bipartite Graphs*, `arXiv:2612.00371v1`).
- **Special Corollary (`d = 4`):** For every $m \ge 1$, there exists a $4$-uniform family on $17^m + 5$ colors attaining exact ratio $W_4(D :: A) / W_4(A) = 4/7 < 1 - e^{-1}$, giving infinitely many width-$4$ counterexamples to Conjecture 8.3 (with prior refutation of Conjecture 8.3 at width $s = d = 3$ due to the Omega Institute, `trureturing` PR #38249).
- **Geometric & Combinatorial Attribution:** The Steiner $3$-design $S(3, q + 1, q^m + 1)$ on $\mathbb{P}^1(\mathbb{F}_{q^m})$ via $\mathrm{PGL}_2(\mathbb{F}_{q^m})$-images of $\mathbb{P}^1(\mathbb{F}_q)$ is classical projective geometry (documented at $q \ge 3$ in Michael Huber, *The Classification of Flag-Transitive Steiner 3-Designs*, 2005, Main Theorem (2)), formalized here directly at $q = 17$ from `GaloisField 17 m` and `GL (Fin 2)` without external design hypotheses. The $18$-point local incidence template uses an explicit kernel-checked partition of all $84$ triples of `Fin 9` into $7$ Steiner triple systems (`STS(9)`).

## Architecture

- [`Challenge.lean`](Challenge.lean) — Clean stock-Mathlib specification of `indexedWeight` and the three target theorems (`sorry` placeholders only).
- [`Interface.lean`](Interface.lean) — Abstract exterior-set incidence interface (`Sharp.Data`, `Hits`, `MinHit`, `base`) using `mark_color_agree`.
- [`Blocker.lean`](Blocker.lean) — Exact classification of inclusion-minimal hitting sets (`base_iff`, `adjoin_iff`).
- [`Weight.lean`](Weight.lean) — Rational and real hitting-set weights and exact `d / (r + d)` ratio calculation (`ratio_from_counts`, `weight_eq_indexed`).
- [`Template18.lean`](Template18.lean) — Kernel-checked `7`-STS(9) partition on `Fin 9` and the `18`-point template on `Bool × Fin 9` (`648` bare triples, `216 * d` facets, unique bare extensions, `5`-set obstruction).
- [`CircleDesign.lean`](CircleDesign.lean) — Direct formalization of $\mathbb{P}^1(\mathbb{F}_{17^m})$ via `OnePoint (GaloisField 17 m)`, sharp $3$-transitivity of `GL (Fin 2)`, and unique circle determination for `S(3, 18, 17^m + 1)`.
- [`Gluing.lean`](Gluing.lean) — Gluing `Template18` onto every circle of `CircleDesign` to instantiate `Sharp.Data (Pt m) (Fin d) 3`.
- [`Solution.lean`](Solution.lean) — Top-level unconditional proofs of all three target theorems (`0 sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml), [`verify.sh`](verify.sh), [`VERIFICATION_REPORT.md`](VERIFICATION_REPORT.md) — Audit metadata and verification artifacts.

## Reproducible Verification

```bash
bash verify.sh
```
