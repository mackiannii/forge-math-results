# Exact Sharpness of the Adjoining-One-List Weight Inequality at $s = d = 3$

**Author:** Mack Ianni (with AI-assisted discovery and Lean 4 formalization; see [AI_DISCLOSURE.md](../../AI_DISCLOSURE.md))  
**Date:** 2026-12-03  
**Formal Artifact:** [`Challenge.lean`](Challenge.lean), [`Solution.lean`](Solution.lean), [`comparator.json`](comparator.json), [`formalization.yaml`](formalization.yaml)

---

## Abstract

For a finite $s$-uniform family $\mathcal{A}$ of sets (lists) with inclusion-minimal hitting-set family $\mathcal{H}(\mathcal{A})$, Allagan, Bobga, Pereyra, Ngwane, and Gao (`arXiv:2612.00371v1`) study the hitting-set weight functional
$$W_s(\mathcal{A}) := \sum_{T \in \mathcal{H}(\mathcal{A})} s^{-|T|}$$
under adjoining a single list $D$ of cardinality $d = ts$ ($0 < t \le 1$) to form $\mathcal{A}^+ := \mathcal{A} \cup \{D\}$. Their Lemma 7.9 establishes the unconditional lower bound
$$W_s(\mathcal{A}^+) \ge \frac{t}{1 + t - 1/s}\, W_s(\mathcal{A}) = \frac{d}{s + d - 1}\, W_s(\mathcal{A}),$$
whereas Conjecture 8.3 (*Sharp adjunction*) proposed strengthening the factor to $1 - e^{-t}$ (sharp as an infimum for pairwise disjoint base lists by Proposition 7.10). Conjecture 8.3 was first refuted by the Omega Institute (`trureturing`, PR #38249) at $s = d = 3$ via an $8$-list family attaining ratio $5/8 = 0.625 < 1 - e^{-1}$, leaving open the exact optimal ratio between $3/5$ and $5/8$.

In this note we determine the exact optimal adjunction ratio at $s = d = 3$:
1. We show that Lemma 7.9 already strictly exceeds $1 - e^{-d/s}$ for every $d \in \{1, 2\}$ and all $s \ge d$, so $(s, d) = (3, 3)$ is the smallest parameter pair where a gap opens.
2. Using the unique $1$-factorization of $K_4$ on a $4$-element set $E$ paired with $D$ ($|D| = 3$), we construct a self-dual $10$-list $3$-uniform intersecting family $\mathcal{A}_{10}$ on $7$ colors attaining
   $$W_3(\mathcal{A}_{10}) = \frac{10}{27}, \qquad W_3(\mathcal{A}_{10}^+) = \frac{2}{9}, \qquad \frac{W_3(\mathcal{A}_{10}^+)}{W_3(\mathcal{A}_{10})} = \frac{3}{5},$$
   matching Lemma 7.9 with **exact equality**.
3. We exhibit the nested progression $\mathcal{A}_8\,(5/8) \subset \mathcal{A}_9\,(19/31) \subset \mathcal{A}_{10}\,(3/5)$, analyze the exact equality conditions of Lemma 7.9, and identify a Steiner-system obstruction ($S(2,3,6)$ does not exist at $s=4$; $D(3,4,8) = 2 < 3$ at $s=5$) for uniform self-dual extensions to $s \ge 4$.
4. The construction $\mathcal{A}_{10}$, complete minimal hitting-set classifications of $\mathcal{A}_{10}$ and $\mathcal{A}_{10}^+$, exact rational weights, `3/5` equality, and implied refutation of Conjecture 8.3 are formally verified in Lean 4.28.0 under standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

---

## 1. Preliminaries and Attribution

Let $\mathcal{A}$ be a finite indexed family of $s$-element subsets ($s \ge 1$) of its color set $C(\mathcal{A}) := \bigcup_{L \in \mathcal{A}} L$. A subset $T \subseteq C(\mathcal{A})$ is a *hitting set* of $\mathcal{A}$ if $T \cap L \neq \emptyset$ for all $L \in \mathcal{A}$. Let $\mathcal{H}(\mathcal{A})$ denote the family of inclusion-minimal hitting sets of $\mathcal{A}$, and define
$$W_s(\mathcal{A}) := \sum_{T \in \mathcal{H}(\mathcal{A})} s^{-|T|}.$$
Given a $d$-element color set $D$ with $0 \le d \le s$, put $t := d/s$ and write $\mathcal{A}^+ := \mathcal{A} \cup \{D\}$.

- **Lemma 7.9 (Allagan et al., `arXiv:2612.00371v1`).** For all $s \ge 1$ and $0 < t \le 1$,
  $$W_s(\mathcal{A}^+) \ge \frac{t}{1 + t - 1/s}\, W_s(\mathcal{A}) = \frac{d}{s + d - 1}\, W_s(\mathcal{A}).$$
- **Conjecture 8.3 (Allagan et al., `arXiv:2612.00371v1`).** Proposed $W_s(\mathcal{A}^+) \ge (1 - e^{-t})\, W_s(\mathcal{A})$.
- **Prior Refutation of Conjecture 8.3 (Omega Institute, 2026-12-03).** Conjecture 8.3 was first disproved by the Omega Institute (`trureturing`, PR #38249, [`allagan-et-al-2026-sharp-adjunction.html`](https://the-omega-institute.github.io/trureturing-mdbook/Problems/allagan-et-al-2026-sharp-adjunction.html)) at $s = d = 3$ via an $8$-list family $\mathcal{A}_8$ on $7$ colors with $W_3(\mathcal{A}_8) = 32/81$, $W_3(\mathcal{A}_8^+) = 20/81$, and ratio $5/8 = 0.625 < 1 - e^{-1} \approx 0.63212$. Their report explicitly left open the sharp optimal ratio achievable by overlapping families between $3/5$ and $5/8$.

---

## 2. Minimality of the Parameter Pair $(s, d) = (3, 3)$

**Proposition 1.** *For every integer $s \ge 1$ and $d \in \{1, 2\}$ with $d \le s$,*
$$\frac{d}{s + d - 1} > 1 - e^{-d/s}.$$

*Proof.* Put $t = d/s > 0$.
- If $d = 1$, then $\frac{1}{s} = t > 1 - e^{-t}$ because $e^{-t} > 1 - t$ for all $t > 0$.
- If $d = 2$, then $s = 2/t \ge 2$ and $\frac{2}{s + 1} = \frac{2t}{2 + t}$. Expanding $e^t$ gives
  $$(2 - t)e^t = 2 + t - \sum_{k=3}^{\infty} \frac{k - 2}{k!}\, t^k < 2 + t \qquad (t > 0).$$
  Dividing by $(2 + t)e^t > 0$ yields $\frac{2 - t}{2 + t} < e^{-t}$, hence $1 - e^{-t} < \frac{2t}{2 + t} = \frac{2}{s + 1}$. $\blacksquare$

Thus Lemma 7.9 already implies Conjecture 8.3 strictly for all $d \le 2$ (and Lemma 7.9 is sharp at $s = d = 2$ via the $3$-list family $\{\{2,3\}, \{0,2\}, \{1,3\}\}$ with $D = \{0,1\}$, which gives $W_2 = 3/4$, $W_2^+ = 1/2$, and ratio $2/3 > 1 - e^{-1}$). Consequently, $(s, d) = (3, 3)$ is the smallest parameter pair where Lemma 7.9 drops below $1 - e^{-t}$ ($3/5 = 0.600$ vs. $1 - e^{-1} \approx 0.63212$).

---

## 3. Exact `3/5` Sharpness Construction at $s = d = 3$

Partition the $7$-element color ground set as $C = D \sqcup E$, where
$$D := \{0, 1, 2\}, \qquad E := \{3, 4, 5, 6\}.$$
Let $\mathcal{M}_0, \mathcal{M}_1, \mathcal{M}_2$ be the unique $1$-factorization of $K_4$ on vertex set $E$:
$$\mathcal{M}_0 = \bigl\{\{3,4\},\, \{5,6\}\bigr\}, \qquad \mathcal{M}_1 = \bigl\{\{3,5\},\, \{4,6\}\bigr\}, \qquad \mathcal{M}_2 = \bigl\{\{3,6\},\, \{4,5\}\bigr\}.$$
Define the $10$-list $3$-uniform family $\mathcal{A}_{10}$ on $C$ by
$$\mathcal{A}_{10} := \binom{E}{3} \;\cup\; \mathcal{B}, \qquad \mathcal{B} := \bigl\{\{i\} \cup M : i \in \{0,1,2\},\ M \in \mathcal{M}_i\bigr\}.$$
Explicitly,
$$\mathcal{A}_{10} = \bigl\{\{3,4,5\},\, \{3,4,6\},\, \{3,5,6\},\, \{4,5,6\},\, \{0,3,4\},\, \{0,5,6\},\, \{1,3,5\},\, \{1,4,6\},\, \{2,3,6\},\, \{2,4,5\}\bigr\}.$$

**Theorem 2 (Exact Sharpness of Lemma 7.9 at $s = d = 3$).**
*For the $3$-uniform family $\mathcal{A}_{10}$ and $D = \{0,1,2\}$:*
1. *$\mathcal{A}_{10}$ is self-dual: $\mathcal{H}(\mathcal{A}_{10}) = \mathcal{A}_{10}$, hence $W_3(\mathcal{A}_{10}) = \dfrac{10}{27}$.*
2. *$\mathcal{H}(\mathcal{A}_{10}^+) = \mathcal{B}$, hence $W_3(\mathcal{A}_{10}^+) = \dfrac{6}{27} = \dfrac{2}{9}$.*
3. *The adjunction ratio matches Lemma 7.9 with exact equality:*
   $$\frac{W_3(\mathcal{A}_{10}^+)}{W_3(\mathcal{A}_{10})} = \frac{2/9}{10/27} = \frac{3}{5} = \left.\frac{t}{1 + t - 1/s}\right|_{s=d=3}.$$

### Proof

**Step 1 ($\mathcal{A}_{10} \subseteq \mathcal{H}(\mathcal{A}_{10})$).**
First observe that $\mathcal{A}_{10}$ is pairwise intersecting:
- Any two triples in $\binom{E}{3}$ share $2$ elements (since $|E| = 4$).
- Any $T \in \binom{E}{3}$ omits only one element of $E$, so it intersects every $2$-element matching edge $M \in \mathcal{M}_i$, hence every $B \in \mathcal{B}$.
- For $B = \{i\} \cup M$ and $B' = \{j\} \cup M'$ in $\mathcal{B}$: if $i = j$, then $i \in B \cap B'$; if $i \neq j$, then $M$ and $M'$ belong to distinct perfect matchings of $K_4$, so $M \neq E \setminus M'$ and hence $M \cap M' \neq \emptyset$.

Thus every $T \in \mathcal{A}_{10}$ is a hitting set of $\mathcal{A}_{10}$. For inclusion-minimality, every $x \in T$ has a private list $L \in \mathcal{A}_{10}$ with $L \cap T = \{x\}$:
- If $T = E \setminus \{e\} \in \binom{E}{3}$ and $x \in T$, then $\{x, e\} \in \mathcal{M}_i$ for a unique $i \in D$, and $L := \{i, x, e\} \in \mathcal{B}$ satisfies $L \cap T = \{x\}$.
- If $T = \{i\} \cup M \in \mathcal{B}$ with $M = \{u, v\}$ and $E \setminus M = \{w, z\}$, then $L_i := \{i, w, z\} \in \mathcal{B}$, $L_u := \{u, w, z\} \in \binom{E}{3}$, and $L_v := \{v, w, z\} \in \binom{E}{3}$ satisfy $L_i \cap T = \{i\}$, $L_u \cap T = \{u\}$, and $L_v \cap T = \{v\}$.

Hence $\mathcal{A}_{10} \subseteq \mathcal{H}(\mathcal{A}_{10})$.

**Step 2 (Every hitting set of $\mathcal{A}_{10}$ contains a member of $\mathcal{A}_{10}$).**
Let $T \subseteq C$ hit $\mathcal{A}_{10}$. Since $T$ meets every $3$-subset of the $4$-set $E$, we must have $|T \cap E| \ge 2$:
- If $|T \cap E| \ge 3$, then $T$ contains a triple in $\binom{E}{3} \subseteq \mathcal{A}_{10}$.
- If $|T \cap E| = 2$, set $M := T \cap E$ and $M' := E \setminus M$. Since $\mathcal{M}_0, \mathcal{M}_1, \mathcal{M}_2$ partition $\binom{E}{2}$ into complementary pairs, there is a unique $i \in D$ with $\{M, M'\} = \mathcal{M}_i$. The list $\{i\} \cup M' \in \mathcal{B}$ is disjoint from $M = T \cap E$, so $T$ must contain $i$; thus $\{i\} \cup M \subseteq T$ with $\{i\} \cup M \in \mathcal{B} \subseteq \mathcal{A}_{10}$.

Therefore $\mathcal{H}(\mathcal{A}_{10}) = \mathcal{A}_{10}$, giving $W_3(\mathcal{A}_{10}) = 10 \cdot 3^{-3} = 10/27$.

**Step 3 ($\mathcal{H}(\mathcal{A}_{10}^+) = \mathcal{B}$).**
Each $B \in \mathcal{B}$ meets $D$ and is already minimal for $\mathcal{A}_{10}$, so $\mathcal{B} \subseteq \mathcal{H}(\mathcal{A}_{10}^+)$. Conversely, let $T$ be any hitting set of $\mathcal{A}_{10}^+$. By Step 2, $T$ contains some $U \in \mathcal{A}_{10}$, and $T$ contains some $i \in D$:
- If $U \in \mathcal{B}$, then $U \subseteq T$ is already in $\mathcal{B}$.
- If $U \in \binom{E}{3}$, then the two disjoint edges of $\mathcal{M}_i$ partition $E$, so by the pigeonhole principle at least one edge $M \in \mathcal{M}_i$ satisfies $M \subseteq U$. Thus $\{i\} \cup M \subseteq U \cup \{i\} \subseteq T$ with $\{i\} \cup M \in \mathcal{B}$.

Hence $\mathcal{H}(\mathcal{A}_{10}^+) = \mathcal{B}$ (zero new minimal hitting sets arise on adjoining $D$), so $W_3(\mathcal{A}_{10}^+) = 6 \cdot 3^{-3} = 2/9$ and
$$\frac{W_3(\mathcal{A}_{10}^+)}{W_3(\mathcal{A}_{10})} = \frac{2/9}{10/27} = \frac{3}{5}. \qquad \blacksquare$$

---

## 4. Nested Witness Hierarchy, Lemma 7.9 Equality, and Higher $s$

### 4.1 Relation to the Omega Institute `5/8` Counterexample
Deleting $E$-triples from $\mathcal{A}_{10}$ yields a clean nested hierarchy on $C = \{0,\dots,6\}$ with $D = \{0,1,2\}$:

| Family | Lists | $|\mathcal{H}(\mathcal{A})|$ | $|\mathcal{H}(\mathcal{A}^+)|$ | $W_3(\mathcal{A})$ | $W_3(\mathcal{A}^+)$ | Ratio $W_3(\mathcal{A}^+)/W_3(\mathcal{A})$ |
| --- | :---: | :---: | :---: | :---: | :---: | :---: |
| $\mathcal{A}_8 = \mathcal{A}_{10} \setminus \{\{3,5,6\},\{4,5,6\}\}$ (Omega PR #38249) | $8$ | $12$ | $8$ | $32/81$ | $20/81$ | $5/8 = 0.625000$ |
| $\mathcal{A}_9 = \mathcal{A}_{10} \setminus \{\{4,5,6\}\}$ | $9$ | $11$ | $7$ | $31/81$ | $19/81$ | $19/31 \approx 0.612903$ |
| $\mathcal{A}_{10} = \binom{E}{3} \cup \mathcal{B}$ (**this note**) | $10$ | $10$ | $6$ | $10/27$ | $2/9$ | **$3/5 = 0.600000$ (Lemma 7.9 exact)** |

Note also that neither $\mathcal{A}_{10}$ nor $\mathcal{A}_{10}^+$ contradicts Allagan et al.'s Conjecture 8.2 ($W_s(\mathcal{A}) \ge (1 - e^{-1})^{\delta(\mathcal{A})}$): $\mathcal{A}_{10}$ is pairwise intersecting ($\tau(\mathcal{A}_{10}) = 1$, $\delta = 9$) and $\mathcal{A}_{10}^+$ has matching number $\tau(\mathcal{A}_{10}^+) = 2$ ($\delta = 9$, since $D$ is disjoint from $\{3,4,5\}$), giving $W_3(\mathcal{A}_{10}^+) = 2/9 \approx 0.2222 \gg (1 - e^{-1})^9 \approx 0.0161$.

### 4.2 Equality Conditions of Lemma 7.9 and Design-Theoretic Obstruction for $s \ge 4$
In Allagan et al.'s proof of Lemma 7.9, let $H$ be the weight of $\mathcal{H}(\mathcal{A})$ meeting $D$, $V = W_s(\mathcal{A}^+)$, and $L$ the weight of nonminimal extensions $Q \cup \{c\}$ ($Q \in \mathcal{H}(\mathcal{A})$, $Q \cap D = \emptyset$, $c \in D$). Equality $V = \frac{t}{1 + t - 1/s} W$ for $t > 1/s$ holds if and only if:
1. $V = H$ (no extension $Q \cup \{c\}$ survives minimality);
2. Every $T \in \mathcal{H}(\mathcal{A})$ meeting $D$ satisfies $|T \cap D| = 1$ and saturates the charge inequality
   $$\sum_{\substack{Q \in \mathcal{H}(\mathcal{A}),\, Q \cap D = \emptyset \\ T \setminus \{c\} \subseteq Q}} s^{-|Q|} = (s - 1) s^{-|T|},$$
   with each $(Q, c)$ charged to a unique $T$.

For uniform self-dual families with $\mathcal{H}_{\text{avoid}} = \binom{E}{s}$ and $\mathcal{H}_{\text{hit}} = \bigcup_{c \in D} \{\{c\} \cup S : S \in \mathcal{F}_c\}$ ($\mathcal{F}_c \subseteq \binom{E}{s-1}$), saturating the charge bound forces $|E| - (s - 1) = s - 1$, i.e. $|E| = 2s - 2$, and unique coverage forces $\{E \setminus S : S \in \mathcal{F}_c\}$ to be a **Steiner system $S(s - 2, s - 1, 2s - 2)$** for every $c \in D$, with no complement collisions across distinct $c \neq c'$:
- **$s = 2$:** $S(0, 1, 2)$ on $|E| = 2$, yielding exact ratio $2/3$ ($d = 2$).
- **$s = 3$:** $S(1, 2, 4)$ on $|E| = 4$ (perfect matchings of $K_4$); $d = 3$ pairwise disjoint copies form the $1$-factorization of $K_4$, yielding $\mathcal{A}_{10}$ and exact ratio $3/5$.
- **$s = 4$:** $S(2, 3, 6)$ does **not** exist (violating $(v - 1)/(k - 1) \in \mathbb{Z}$).
- **$s = 5$:** $S(3, 4, 8)$ exists uniquely ($\mathrm{AG}(3,2)$ of $14$ quadruples) and is complement-closed, so avoiding complement collisions requires pairwise disjoint copies; however, the maximum number of pairwise disjoint $S(3, 4, 8)$ on $8$ points is $D(3, 4, 8) = 2 < 3$ (verified over all $30$ copies on $8$ points).

**Open Question.** For $s \ge 4$ and $3 \le d \le s$, can non-uniform hitting-set families achieve exact equality $d/(s + d - 1)$ in Lemma 7.9, or is the optimal overlapping adjunction ratio strictly larger than $d/(s + d - 1)$ at $s = 4$?

---

## 5. Verification

See [`VERIFICATION_REPORT.md`](VERIFICATION_REPORT.md) and [`verify.sh`](verify.sh) for complete machine-checked Lean 4.28.0 verification results, exact SHA-256 hashes, cross-environment `Challenge`/`Solution` comparator output, transitive axiom audit, and `lean4checker --fresh` replay.
