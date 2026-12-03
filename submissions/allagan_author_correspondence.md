# Staged Author Correspondence: Sharpness of Lemma 7.9 (`arXiv:2612.00371v1`)

> **STAGED — DO NOT SEND UNTIL APPROVED.** Fill in `<PUBLIC_REPO_URL>` and confirm recipient list before sending.

- **To:** Julian Allagan (`jallagan@umes.edu`)
- **Cc:** Benkam Bobga Jr. (`benkam.bobga@ung.edu`), Kevin Pereyra (`kdpereyra@unsl.edu.ar`), Fidele F. Ngwane (`ngwanef@mailbox.sc.edu`), Shanzhen Gao (`sgao@vsu.edu`)
- **Subject:** Exact 3/5 sharpness of Lemma 7.9 at s = d = 3 in arXiv:2612.00371v1

---

Dear Professor Allagan, Professor Bobga, Professor Pereyra, Professor Ngwane, and Professor Gao,

I enjoyed reading your recent preprint *"Beyond the First Two Choice-Number Thresholds of Complete Bipartite Graphs"* (`arXiv:2612.00371v1`).

As you may already have seen, the Omega Institute (`trureturing`, PR #38249) recently reported an $8$-list $3$-uniform family on $7$ colors refuting Conjecture 8.3 (*Sharp adjunction*) at $s = d = 3$ with ratio $W_3(\mathcal{A}_8^+) / W_3(\mathcal{A}_8) = 5/8 = 0.625 < 1 - e^{-1}$, leaving open the sharp minimum ratio between $5/8$ and your Lemma 7.9 lower bound $t / (1 + t - 1/s) = 3/5$.

Using AI-assisted computational search and formal verification in Lean 4, we found a simple $10$-list self-dual extension of that construction showing that **Lemma 7.9 is in fact exactly sharp at $s = d = 3$**:

Partition $C = D \sqcup E$ with $D = \{0,1,2\}$ and $E = \{3,4,5,6\}$, and let $\mathcal{M}_0 = \{34, 56\}$, $\mathcal{M}_1 = \{35, 46\}$, $\mathcal{M}_2 = \{36, 45\}$ be the unique $1$-factorization of $K_4$ on $E$. Define
$$\mathcal{A}_{10} := \binom{E}{3} \cup \bigl\{\{i\} \cup M : i \in \{0,1,2\},\; M \in \mathcal{M}_i\bigr\},$$
explicitly the $10$ triples $\{345, 346, 356, 456, 034, 056, 135, 146, 236, 245\}$. Then:
1. $\mathcal{A}_{10}$ is pairwise intersecting and self-dual: $\mathcal{H}(\mathcal{A}_{10}) = \mathcal{A}_{10}$, giving $W_3(\mathcal{A}_{10}) = 10/27$.
2. Adjoining $D = \{0,1,2\}$ eliminates the four triples in $\binom{E}{3}$ and creates no new minimal hitting sets (since every $3$-subset of $E$ contains an edge of $\mathcal{M}_i$ for each $i \in D$), so $\mathcal{H}(\mathcal{A}_{10}^+) = \mathcal{A}_{10} \setminus \binom{E}{3}$ and $W_3(\mathcal{A}_{10}^+) = 6/27 = 2/9$.
3. Consequently $W_3(\mathcal{A}_{10}^+) / W_3(\mathcal{A}_{10}) = (2/9)/(10/27) = 3/5$, matching Lemma 7.9 with exact equality. (Deleting one or two triples of $\binom{E}{3}$ recovers an intermediate $9$-list family with ratio $19/31$ and the Omega $8$-list witness with ratio $5/8$.)

In a short accompanying note, we also note two small structural observations:
- For all $d \in \{1, 2\}$ and all $s \ge d$, Lemma 7.9 already strictly exceeds $1 - e^{-d/s}$ (so $(s, d) = (3, 3)$ is the smallest parameter pair where a gap opens, and $\mathcal{A}_{10}^+$ still satisfies Conjecture 8.2 with wide margin).
- Within the uniform self-dual ansatz $\mathcal{H}_{\text{avoid}} = \binom{E}{s}$, saturating Lemma 7.9's charge bound requires $|E| = 2s - 2$ and complement Steiner systems $S(s - 2, s - 1, 2s - 2)$ without complement collisions, which fails at $s = 4$ (non-existence of $S(2,3,6)$) and at $s = 5$ for $d \ge 3$ ($D(3,4,8) = 2 < 3$).

I have staged a concise note (`MANUSCRIPT.md` / `MANUSCRIPT.tex`) together with a standalone Lean 4.28.0 verification (`Challenge.lean` / `Solution.lean`, checked with `lean4checker --fresh` under standard axioms only) at `<PUBLIC_REPO_URL>`.

Before posting anything publicly, I would greatly appreciate your independent mathematical review — in particular:
1. Whether this $3/5$ sharpness construction or equality analysis for Lemma 7.9 is already known to you or appears in your working notes/supplementary material; and
2. Whether you see any inaccuracies in how we state Lemma 7.9, Conjecture 8.3, or the connection to Conjecture 8.2.

Thank you very much for your time and for an engaging paper.

Best regards,  
Mack Ianni
