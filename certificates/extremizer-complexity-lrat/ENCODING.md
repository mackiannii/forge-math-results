# Mathematical CNF Encoding, Symmetry Breaking, and Cube-and-Conquer Audit

This document specifies the exact propositional (DIMACS CNF) encodings, WLOG symmetry reductions, and Cube-and-Conquer (CnC) completeness checks implemented in [`src/`](src/).

Every constraint translates the necessary and sufficient instance-wise equality criterion proved in [`minimum-palette.md`](../../results/general-sharp-adjunction/structure/minimum-palette.md) §§2–3 and [`palette-gap.md`](../../results/general-sharp-adjunction/structure/palette-gap.md), with zero assumptions of self-duality, fixed facet cardinality, or list uniformity beyond the problem definition itself.

---

## 1. General Exact Encoding (`src/sat_encoder.py`)

Fix integer parameters $2 \le d \le s$ and exterior palette size $n_E = |E| \ge s + d - 2$, with exterior set $E = \{0, \dots, n_E - 1\}$ and marker set $D = \{c_0, \dots, c_{d-1}\}$ disjoint from $E$.

By the local-exchange theorem ([`minimum-palette.md`](../../results/general-sharp-adjunction/structure/minimum-palette.md) §§2–3), an $s$-uniform list family $\mathcal{A}$ on $E \cup D$ attains exact equality
$$
\frac{W_s(\mathcal{A} \cup \{D\})}{W_s(\mathcal{A})} = \frac{d}{s + d - 1}
$$
if and only if $\mathcal{A} = \mathcal{A}_0 \sqcup \mathcal{A}_1$ satisfies:
1. Every list in $\mathcal{A}_0$ lies in $\binom{E}{s}$; every list in $\mathcal{A}_1$ has the form $P \cup \{c\}$ for a unique color $c \in D$ and an $(s-1)$-subset ("petal") $P \in \binom{E}{s-1}$, with each $P$ carrying at most one color.
2. Call $X \subseteq E$ *$\mathcal{A}_0$-free* if $X$ contains no $L \in \mathcal{A}_0$. Every avoiding minimal transversal $Q \subseteq E$ has $|Q| \ge d$, so its exterior omission $B = E \setminus Q$ has $|B| \le n_E - d$ and every maximal $\mathcal{A}_0$-free set ("facet") $F$ has $|F| \le \max_f := n_E - d + 1$ (since $F$ has a core $C = E \setminus F$ with avoiding completions $C \cup \{y\}$, $y \in P \subseteq F$).
3. **(P2) Facet–petal rigidity:** Every maximal $\mathcal{A}_0$-free set $F$ ($s-1 \le |F| \le \max_f$) contains at least one petal $P \subseteq F$, and for every petal $P \subseteq F$ and every $y \in P$, the set $F \setminus \{y\}$ is a *bare avoiding omission* (free, petal-free, and maximally so — every $F' = (F \setminus \{y\}) \cup \{x\}$ is either non-free or contains a petal). Note that this automatically forces $F$ to contain a *unique* petal $P$.
4. **(P3) Bare-omission pivot bijection:** Every bare avoiding omission $B$ ($s-2 \le |B| \le \max_f - 1$) satisfies:
   - **(a)** For every $x \in E \setminus B$, if $B \cup \{x\}$ is $\mathcal{A}_0$-free then $B \cup \{x\}$ is maximal $\mathcal{A}_0$-free (`max_free[B+x]`).
   - **(b)** For every color $c \in \{0, \dots, d-1\}$, there is *exactly one* $x \in E \setminus B$ such that $B \cup \{x\}$ is maximal $\mathcal{A}_0$-free and contains a color-$c$ petal (`hit_c[B+x, c]`).
5. At least one bare avoiding omission exists (equivalently, $W_s(\mathcal{A} \cup \{D\}) < W_s(\mathcal{A})$).

### Propositional Variables and Tseitin Definitions (`encode_exact_equality`)

For each subset $X \subseteq E$ encoded as an integer bitmask:
- `free[X]` for $s \le |X| \le \max_f$: indicator that $X$ contains no list of $\mathcal{A}_0$.
  - For $|X| = s$, `~free[X]` means $X \in \mathcal{A}_0$.
  - For $s+1 \le |X| \le \max_f$: `free[X] <-> AND_{x in X} free[X \ {x}]`.
  - For $|X| = \max_f + 1$ (when $\max_f + 1 \le n_E$): `OR_{x in X} ~free[X \ {x}]` (no free $(\max_f + 1)$-set).
- `pet[P, c]` for $|P| = s-1$, $c \in \{0, \dots, d-1\}$: indicator that $P \cup \{c\} \in \mathcal{A}_1$, with pairwise mutual exclusion `~pet[P, c1] \/ ~pet[P, c2]`.
- `has_pet_c[X, c]` and `any_pet[X]` for $s-1 \le |X| \le \max_f$: defined bottom-up by Tseitin disjunctions over $(|X|-1)$-subsets and colors.
- `max_free[F]` for $s-1 \le |F| \le \max_f$: `free[F] /\ AND_{y not in F} ~free[F + y]`.
- `blocked[F]` for $s-1 \le |F| \le \max_f$: `~free[F] \/ any_pet[F]`.
- `avoid_B[B]` for $s-2 \le |B| \le \max_f - 1$: `free[B] /\ ~any_pet[B] /\ AND_{x not in B} blocked[B + x]`.
- `hit_c[F, c]` for $s-1 \le |F| \le \max_f$: `max_free[F] /\ has_pet_c[F, c]`.

The clauses directly assert (P2), (P3a), (P3b) via pairwise `exactly_one`, and `OR_B avoid_B[B]`.

### Exhaustive Branching by Minimum Avoiding Size `q` (`encode_exact_equality_branch`)

Let $q = \min \{|Q| : Q \text{ avoiding minimal transversal}\}$. By [`palette-gap.md`](../../results/general-sharp-adjunction/structure/palette-gap.md):
- If $n_E = s + d - 2$, then $q = d$.
- If $n_E > s + d - 2$, every avoiding $Q$ has $|E \setminus Q| \ge s - 1$, hence $q \in \{d, d+1, \dots, n_E - s + 1\}$ (`valid_q_range(s, d, n_E)`).

For fixed $q$, permuting $E$ and $D$ establishes WLOG:
1. $Q^* = \{0, \dots, q-1\}$ is an avoiding minimal transversal of minimum size $q$, so $B^* = \{q, \dots, n_E - 1\}$ satisfies `avoid_B[B*]` and `~avoid_B[B]` for all $|B| > n_E - q$.
2. The unique color-$c$ pivot in $Q^*$ is $x_c = c$ (`max_free[B* + c]` and some petal in $B^* + c$ has color $c$), while non-pivots $x \in \{d, \dots, q-1\}$ satisfy `~free[B* + x]`.
3. Color $0$'s unique petal inside $B^* \cup \{0\}$ is $P_0 = \{0\} \cup S_0$ with $S_0 = \{q, \dots, q+s-3\}$.
4. Optionally (`pin_color1 = k1`), partition by $k_1 = |S_1 \cap S_0| \in [\max(0, 2(s-2) - (n_E - q)),\, s-2]$ and pin $S_1 = S_0[:k_1] \cup R[:(s-2-k_1)]$, where $R = \{q+s-2, \dots, n_E - 1\}$.

### Exact Brute-Force Equivalence (`src/validate_encoding.py`)

`validate_encoding.py` enumerates every projected model `(A_0, A_1)` of `encode_exact_equality` via exact DPLL and verifies 1-to-1 set equality against exhaustive $2^{\binom{n_E+d}{s}}$ (or full exterior + petal) brute-force enumeration using `fractions.Fraction`:
- `(2, 2, 2)`: `2 == 2`
- `(2, 2, 3)`: `6 == 6`
- `(3, 2, 3)`: `0 == 0`
- `(3, 2, 4)`: `0 == 0`
- `(3, 3, 4)`: `6 == 6`

---

## 2. Top-Boundary Compact Encoding (`src/q_top_compact.py`)

When $n_E > s + d - 2$ and $q = q_{\max} := n_E - s + 1$, every avoiding minimal transversal has size *exactly* $q$ (none can be smaller by definition of $q$, and none can be larger since $|E \setminus Q| \ge s - 1$). Consequently:
- Every bare avoiding omission $B$ has cardinality $|B| = s - 1$.
- Every maximal $\mathcal{A}_0$-free set (facet) $F$ has cardinality $|F| = s$, and no $(s+1)$-subset of $E$ is $\mathcal{A}_0$-free.
- Every $(s-1)$-set $P$ is either a colored petal or a bare avoiding omission (`avoid[P] <-> ~any_pet[P]`), and every petal extends to at least one free $s$-set.
- Every $(s-2)$-subset $Y \subseteq E$ contains no petal or pure list, so extends to at least one bare $(s-1)$-set (`OR_{x not in Y} avoid[Y + x]`).

`encode_top_q(s, d, n_E)` drops all variables of size $> s$, reducing `(4, 4, 10)` from `11,541` variables / `142,631–143,096` clauses down to **`1,770` variables / `23,187` clauses** (`q = 7`). Running `src/q_top_compact.py` directly checks exact DPLL solution-set equivalence against `encode_exact_equality_branch` on `(3, 2, 5) q = 3`.

---

## 3. Canonical Orbit Reduction & Stabilizer Symmetry Breaking (`src/audit_q7_cnc.py`)

At the top boundary $q = n_E - (s - 1)$, fix $B^* = \{q, \dots, n_E - 1\}$ ($|B^*| = s - 1$), pivots $\{0, \dots, d-1\}$ with `hit[B* + c, c]`, and non-pivots $N_{\mathrm{np}} = \{d, \dots, q-1\}$ with `~free[B* + x]`.

Each facet $B^* \cup \{c\}$ ($c \in \{0, \dots, d-1\}$) contains a unique color-$c$ petal $P_c = \{c\} \cup S_c$ where $S_c \in \binom{B^*}{s-2}$.

### Proof of the $81 \to 4$ Canonical Orbit Reduction at `(4, 4, 10) q = 7`

At $(s, d, n_E, q) = (4, 4, 10, 7)$, we have $B^* = \{7, 8, 9\}$, pivots $\{0, 1, 2, 3\}$, non-pivots $\{4, 5, 6\}$, and each $S_c \in \binom{\{7,8,9\}}{2} = \{\{7,8\}, \{7,9\}, \{8,9\}\}$. There are $3^4 = 81$ possible tuples $(S_0, S_1, S_2, S_3)$.

The symmetry group fixing $B^*$ setwise, fixing the pivot–color matching $(c, c)$, and fixing $\{4, 5, 6\}$ pointwise is
$$
G_0 = S_4^{\mathrm{diag}} \times S_3(\{7, 8, 9\}), \qquad |G_0| = 24 \times 6 = 144,
$$
where $\pi \in S_4^{\mathrm{diag}}$ permutes pivots $0,1,2,3$ and colors $0,1,2,3$ simultaneously, and $\tau \in S_3(\{7, 8, 9\})$ permutes $B^*$.

Two tuples $(S_0, S_1, S_2, S_3)$ lie in the same $G_0$-orbit if and only if the multiset of multiplicities with which the three pairs $\{7,8\}, \{7,9\}, \{8,9\}$ occur is the same partition of $4$ into at most $3$ parts. There are exactly **4** such partitions:

| Case | Partition | Canonical representative $(S_0, S_1, S_2, S_3)$ | Orbit size | Stabilizer $|H|$ in $G_0$ | Full stabilizer $|G| = 6|H|$ | Base vars | Base clauses |
|---:|---|---|---:|---:|---:|---:|---:|
| `c0` | `400` | `((7,8), (7,8), (7,8), (7,8))` | `3` | `48` | `288` | `1,826` | `23,535` |
| `c1` | `310` | `((7,8), (7,8), (7,8), (7,9))` | `24` | `6` | `36` | `1,819` | `23,493` |
| `c2` | `220` | `((7,8), (7,8), (7,9), (7,9))` | `18` | `8` | `48` | `1,826` | `23,535` |
| `c3` | `211` | `((7,8), (7,8), (7,9), (8,9))` | `36` | `4` | `24` | `1,805` | `23,409` |
| **Total** | | | **`81`** | | | | |

Check by Orbit–Stabilizer: $3 \cdot 48 = 24 \cdot 6 = 18 \cdot 8 = 36 \cdot 4 = 144 = |G_0|$, and $3 + 24 + 18 + 36 = 81 = 3^4$. The function `verify_81_reduction()` in [`src/audit_q7_cnc.py`](src/audit_q7_cnc.py) verifies this exact disjoint partition exhaustively.

### Sound Crawford Lex-Leader Symmetry Breaking (`build_canonical_general`)

For each canonical representative `base`, the residual symmetry group of the pinned formula factors as a direct product $H \times S(N_{\mathrm{np}})$, where:
- $H \le S_d^{\mathrm{diag}} \times S_{s-1}(B^*)$ fixes the pinned petals $\{P_c\}$ and fixes $N_{\mathrm{np}}$ pointwise;
- $S(N_{\mathrm{np}})$ permutes the non-pivots $N_{\mathrm{np}} = \{d, \dots, q-1\}$ and fixes the core $C = \{0, \dots, d-1\} \cup B^*$ and all colors pointwise.

Because $V = V_H \mathbin{\Vert} V_{\mathrm{np}}$ is ONE single global ordering of semantic variables (`free_s` and `pet`) in which:
- every $g \in H$ preserves $V_H$ setwise, and
- every $h \in S(N_{\mathrm{np}})$ fixes $V_H$ pointwise and preserves $V_{\mathrm{np}}$ setwise,

any lex-minimum solution $x^*$ under the full group $H \times S(N_{\mathrm{np}})$ simultaneously satisfies $x^* \le_{\mathrm{lex}} g(x^*)$ on $V_H$ for every $g \in H$ AND $x^* \le_{\mathrm{lex}} h(x^*)$ on $V_{\mathrm{np}}$ for every adjacent transposition $h = (a\; b) \in S(N_{\mathrm{np}})$. Truncating each lex-leader chain to `max_bits = 8` prefix bits is strictly weaker than full lex-minimality, hence **100% satisfiability-preserving** (never eliminates all solutions of a satisfiable orbit).

Both controls in `src/audit_q7_cnc.py` confirm soundness empirically:
- **Positive control `(4, 2, 7) q = 4`:** 2 canonical cases; case `1` remains **SAT** and decodes to the 35-list disjoint-Fano-planes extremizer (`ratio = 2/5`).
- **Negative control `(4, 4, 9) q = 6`:** 4 canonical cases; all 4 are **UNSAT+LRAT** verified in pure Python.

---

## 4. Exhaustive Cube-and-Conquer Split Coverage (`src/audit_q7_tree.py`)

For `(4, 4, 10) q = 7`, [`src/solve_4_4_10_q7_multiway.py`](src/solve_4_4_10_q7_multiway.py) recursively partitions timed-out nodes into disjoint sub-cubes — predominantly multi-way `exactly_one` pivot partitions (`avoid[B]` forced $\implies \bigvee_{x \in \mathrm{surv}} \mathrm{hit}[B \cup \{x\}, c]$) and occasional binary splits (`v` vs `~v`) — producing **700 leaf CNFs and 700 LRAT refutations** (`c0`: 104, `c1`: 184, `c2`: 127, `c3`: 285).

**Zero solver trust is required for split completeness.** [`src/audit_q7_tree.py`](src/audit_q7_tree.py) reads *only* the 700 leaf `.cnf`/`.lrat` files on disk and reconstructs the entire proof tree from scratch:
1. Rebuilds the exact 4 canonical base CNFs `c0..c3` via `build_canonical_general(4, 4, 10, base)` and verifies that every leaf `.cnf` begins identically with its base CNF followed solely by unit clauses encoding its path cube `cube(leaf)`.
2. Reconstructs all **261 internal split nodes** across the 4 trees (`c0`: 43, `c1`: 68, `c2`: 37, `c3`: 113; arity breakdown: 30 two-way, 91 three-way, 76 four-way, and 64 five-way splits, satisfying the tree identity $4 + 30\cdot 1 + 91\cdot 2 + 76\cdot 3 + 64\cdot 4 = 700$ leaves).
3. For every internal node $N$ with path cube $\mathrm{cube}(N)$ and child literals $L_1, \dots, L_k$, checks directly via pure unit propagation (`propagate_cube`) that
   $$
   \mathrm{base\_cnf} \;\land\; \mathrm{cube}(N) \;\land\; \neg L_1 \;\land\; \dots \;\land\; \neg L_k \;\vdash_{\mathrm{UP}}\; \bot.
   $$
   Hence $\mathrm{base\_cnf} \land \mathrm{cube}(N) \models L_1 \lor \dots \lor L_k$ holds unconditionally at every single internal split!
4. Checks that every leaf `.lrat` derives the empty clause (`0`) and (with `--verify-lrat`) checks all 700 leaves with the independent pure-Python RUP/LRAT checker [`src/lrat_verify.py`](src/lrat_verify.py).

All 4 canonical orbit specs, all 261 UP-verified internal splits, and all 700 leaf filenames, cubes, byte sizes, clause/add/del counts, and SHA-256 digests are recorded in [`certificates/q7_split_tree_manifest.json`](certificates/q7_split_tree_manifest.json).

---

## 5. Cardinality Encoding for Minimum List Count (`src/min_lists.py`)

To determine exact minimum list counts $L = |\mathcal{A}_0| + |\mathcal{A}_1|$ at fixed $(s, d, n_E)$ (e.g., `|A| <= 23` UNSAT at `(3, 2, 8)`, `|A| <= 34` UNSAT at `(4, 2, 7)`, and `|A| <= 9` UNSAT at `(3, 3, 5..8)`), `src/min_lists.py` appends a standard Sinz sequential counter (`add_at_most_k`) over the indicator literals:
- `~free[U]` for every $U \in \binom{E}{s}$ (if $s \le \max_f$, otherwise fixed count $\binom{n_E}{s}$), and
- `any_pet[P]` (defined via `iff_or` over `pet[P, c]`) for every $P \in \binom{E}{s-1}$.

Because Sinz's counter is an exact encoding of $\sum \ell_i \le K$ introducing only auxiliary variables, UNSAT of the augmented CNF proves unconditionally that no sharp family on $E$ has $\le K$ lists.
