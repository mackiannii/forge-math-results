# SAT/LRAT Extremizer Complexity Certificates

Complete propositional (DIMACS CNF + native LRAT) certification, exact rational witnesses, elementary infinite families, and bounded-list Conjecture 8.3 refutations for the minimum exterior palette $N(s, d)$ and minimum list count $L(s, d)$ of sharp weighted hitting-set adjunction extremizers.

This certificate package accompanies [`results/general-sharp-adjunction/`](../../results/general-sharp-adjunction/) and [`results/extremizer-rigidity/`](../../results/extremizer-rigidity/) in `forge-math-results`.

---

## 1. Definitions & Elementary Lower Bound on $L(s, d)$

Let $2 \le d \le s$ be integers. Given a finite family $\mathcal{A}$ of distinct $s$-element lists over a finite ground set and a $d$-element marker list $D$ with $D \notin \mathcal{A}$, let $b(\mathcal{A})$ denote the inclusion-minimal hitting sets (transversals) of $\mathcal{A}$ and define the weighted hitting-set polynomial
$$
W_s(\mathcal{A}) := \sum_{T \in b(\mathcal{A})} s^{-|T|}.
$$
By Lemma 7.9 of Allagan et al. (`arXiv:2612.00371v1`, unconditionally formalized in [`results/extremizer-rigidity/`](../../results/extremizer-rigidity/)),
$$
\frac{W_s(\mathcal{A} \cup \{D\})}{W_s(\mathcal{A})} \;\ge\; \frac{d}{s + d - 1}.
$$
Let $E := \bigl(\bigcup \mathcal{A}\bigr) \setminus D$ be the *exterior palette* of $\mathcal{A}$. For every $2 \le d \le s$, define:
- **$N(s, d)$**: the minimum exterior palette size $|E|$ over all $s$-uniform families $\mathcal{A}$ attaining exact equality $W_s(\mathcal{A} \cup \{D\}) / W_s(\mathcal{A}) = d / (s + d - 1)$.
- **$L(s, d)$**: the minimum list count $|\mathcal{A}|$ over all $s$-uniform families $\mathcal{A}$ attaining exact equality $W_s(\mathcal{A} \cup \{D\}) / W_s(\mathcal{A}) = d / (s + d - 1)$.

### Theorem (Elementary Lower Bound on $L(s, d)$)

For every sharp $s$-uniform family $\mathcal{A} = \mathcal{A}_0 \sqcup \mathcal{A}_1$ with $2 \le d \le s$ and exterior palette $E$ (where $\mathcal{A}_0 = \{L \in \mathcal{A} : L \subseteq E\}$ and $\mathcal{A}_1 = \mathcal{A} \setminus \mathcal{A}_0$):
1. Outside $(s, d) = (2, 2)$ and the minimum-palette Steiner case $(d = s,\; |E| = 2s - 2)$,
   $$
   |\mathcal{A}| \;\ge\; \max\!\bigl(2d + 1,\; d + \lceil |E|/s \rceil\bigr) \;\ge\; \max\!\bigl(2d + 1,\; d + \lceil N(s, d)/s \rceil\bigr).
   $$
2. In the minimum-palette Steiner case $(d = s,\; |E| = 2s - 2)$, $|\mathcal{A}| = \binom{2s - 2}{s} + \binom{2s - 2}{s - 1} = \binom{2s - 1}{s}$ (namely $L = 3$ at $s = 2$ and $L = 10$ at $s = 3$).

#### Proof

By [`minimum-palette.md`](../../results/general-sharp-adjunction/structure/minimum-palette.md) §§2–3, every list $L \in \mathcal{A}_1$ has the form $P \cup \{c\}$ for a unique color $c \in D$ and $(s-1)$-subset $P \subset E$, and the cores $C = T \setminus \{c\}$ of hitting old minimal transversals $T \in b(\mathcal{A})$ are precisely the minimal transversals $b(\mathcal{A}_0)$ of $\mathcal{A}_0$.

1. **$\bigcup \mathcal{A}_0 = E$, hence $|\mathcal{A}_0| \ge \lceil |E|/s \rceil$.**
   Suppose $v \in E \setminus \bigcup \mathcal{A}_0$. Because $v$ meets no list in $\mathcal{A}_0$, $v$ lies in no core $C \in b(\mathcal{A}_0)$. Every avoiding minimal transversal $Q$ has $d \ge 2$ distinct exchange pivots $x_c \in Q$ ($c \in D$) whose deletions $Q \setminus \{x_c\}$ are cores; taking two distinct colors $c_1 \ne c_2$ gives $Q = (Q \setminus \{x_{c_1}\}) \cup (Q \setminus \{x_{c_2}\})$, so $v \notin Q$ for every avoiding $Q$. Moreover, for every marked list $L = P \cup \{c\} \in \mathcal{A}_1$, the set $((E \cup D) \setminus L) \cup \{c\}$ hits all of $\mathcal{A}$ (by $s$-uniformity and distinctness of lists) while $(E \cup D) \setminus L$ misses $L$; any minimal hitting subset $T = C \cup \{c\} \subseteq ((E \cup D) \setminus L) \cup \{c\}$ has core $C$ uniquely missing $L$, so $C \cup \{y\}$ is an avoiding minimal transversal for every $y \in P$. Thus $v \notin P$ for every $P \cup \{c\} \in \mathcal{A}_1$, contradicting $v \in E = (\bigcup \mathcal{A}) \setminus D$. Since each $L \in \mathcal{A}_0$ has size $s$, $|\mathcal{A}_0| \ge \lceil |E|/s \rceil$.

2. **$|\mathcal{A}_1| \ge d$.**
   Fix any avoiding minimal transversal $Q$. For each $c \in D$, the core $Q \setminus \{x_c\}$ misses a unique marked list $P_c \cup \{c\} \in \mathcal{A}_1$. Distinct colors $c \in D$ give distinct lists in $\mathcal{A}_1$, so $|\mathcal{A}_1| \ge d$.

3. **$|\mathcal{A}_0| \ge d + 1$ outside $(2, 2)$ and $(d = s,\; |E| = 2s - 2)$.**
   By the rank-and-palette rigidity theorem ([`palette-gap.md`](../../results/general-sharp-adjunction/structure/palette-gap.md)), outside the minimum-palette Steiner case every avoiding minimal transversal has $|Q| \ge d + 1$, so every core $C \in b(\mathcal{A}_0)$ has $|C| \ge d$. Picking one element from each list of $\mathcal{A}_0$ yields a transversal of size $\le |\mathcal{A}_0|$, so $|\mathcal{A}_0| \ge d$. If $|\mathcal{A}_0| = d$, then every transversal picking one element per list of $\mathcal{A}_0$ must have full cardinality $d$, forcing the lists of $\mathcal{A}_0$ to be pairwise disjoint. By the Hamming-graph spectrum obstruction ([`minimum-palette.md`](../../results/general-sharp-adjunction/structure/minimum-palette.md) §3), pairwise-disjoint $\mathcal{A}_0$ occurs only when $(s, d) = (2, 2)$. Hence $|\mathcal{A}_0| \ge d + 1$.

Combining (1)–(3) yields $|\mathcal{A}| = |\mathcal{A}_0| + |\mathcal{A}_1| \ge \max(d + 1, \lceil |E|/s \rceil) + d = \max(2d + 1, d + \lceil |E|/s \rceil)$. At the minimum Steiner palette ($d = s, |E| = 2s - 2$), $\mathcal{A}_0 = \binom{E}{s}$ and every $(s-1)$-subset of $E$ is colored once, giving $|\mathcal{A}| = \binom{2s-2}{s} + \binom{2s-2}{s-1} = \binom{2s-1}{s}$. $\square$

---

## 2. Reconciled $(N(s, d), L(s, d))$ Parameter Table

**Prior-art & companion-work attribution:**
- Lemma 7.9 and Conjecture 8.3 are due to **Allagan et al.** (`arXiv:2612.00371v1`).
- The first refutation of Conjecture 8.3 (`5/8` at $s = d = 3$) is due to **Omega Institute** (`trureturing` PR #38249).
- Earlier companion results in [`results/general-sharp-adjunction/structure/`](../../results/general-sharp-adjunction/structure/README.md) established the minimum-palette Steiner characterization and disjoint-$\mathcal{A}_0$ theorem (`minimum-palette.md`), rank rigidity and $N(5, 3) = 9$ (`palette-gap.md`, `higher-widths.md`, `complementary-rigidity.md`), the $N(4, 4) \ge 10$ exclusion (`order-nine.md`, 15 RUP certificates, 164,834 steps), the 18-point `width_four` construction for $(4, 2), (4, 3), (4, 4)$ (`width_four.py`, `projective-lines.md`, `two-half-spectrum.md`), the cyclic width-3 constructions (`cyclic.py`), and the 11-point modular/Witt witnesses for $(5, 2)$ and $(6, 2)$ (`higher-widths.md`).

| $(s, d)$ | Exact / Best $N(s, d)$ | Best $L(s, d)$ | Status, Witness & Obstruction |
|---|---|---|---|
| `(2, 2)` | **`2`** (exact) | **`3`** (exact) | Minimum palette (`|A0|=1, |A1|=2`); matching-cube gives `N=2m, L=m+2` for all $m \ge 1$ |
| `(3, 2)` | **`8`** (exact) **[NEW]** | $\in [5, 24]$ (**`= 24` at `n_E = 8`**) **[NEW]** | Exhaustive brute force $n_E = 3$ (`0`); LRAT UNSAT $n_E = 4, 5, 6, 7$; SAT **24-list** witness at $n_E = 8$ (improves `cyclic.py`'s $N = 17$); LRAT UNSAT $|A| \le 23$ at $n_E = 8$ |
| `(3, 3)` | **`4`** (exact) | $\in [7, 10]$ (`= 10` at `n_E = 4`; $\ge 10$ for $n_E \le 8$) | `A_10` at $n_E = 4$ ([`allagan-2026-lemma79-sharpness`](../../results/allagan-2026-lemma79-sharpness/)); LRAT UNSAT $|A| \le 9$ for $n_E = 5, 6, 7, 8$; elementary $L \ge 7$ for $n_E \ge 5$ |
| `(4, 2)` | **`7`** (exact) **[NEW]** | $\in [5, 35]$ (**`= 35` at `n_E = 7`**) **[NEW]** | LRAT UNSAT $n_E = 5, 6$; discovered **two disjoint Fano planes `S(2, 3, 7)`** witness at $n_E = 7$ (`35` lists); LRAT UNSAT $|A| \le 34$ at $n_E = 7$ |
| `(4, 3)` | **`[10, 18]`** **[NEW $\ge 10$]** | $[7, 2580]$ | LRAT UNSAT $n_E = 6, 7, 8$ + **all $n_E = 9$ branches (`q = 3, 4, 5, 6`, 12 LRAT proofs)**; upper bound `width_four.py` ($N = 18$, `2,580` lists) |
| `(4, 4)` | **`[11, 18]`** **[NEW $\ge 11$]** | $[9, 2364]$ | Earlier companion `order-nine.md` gave $N \ge 10$ (15 RUP proofs); **this corpus certifies $n_E = 6, 7, 8, 9$ AND pushes past $N = 9$ by refuting $n_E = 10$ via 751 LRAT proofs**; upper bound `width_four.py` ($N = 18$, `2,364` lists) |
| `(5, 2)` | **`{10, 11}`** **[NEW $\ge 10$]** | $[5, 462]$ | LRAT UNSAT $n_E = 6, 7, 8, 9$; $n_E = 10$ `q = 2, 3, 4` LRAT UNSAT (`q = 5, 6` timed out at 90s); companion `higher-widths.md` gives $N = 11$ (`462` lists) |
| `(5, 3)` | **`9`** (exact, companion) | $[7, 126]$ | Companion `palette-gap.md` & `complementary-rigidity.md`: 3 LRAT proofs at $N = 8$ (`205, 296, 161` steps) + `AG(2, 3)` / Witt `S(5, 6, 12)` (`126` lists) |
| `(5, 5)` | **`>= 9`** **[NEW]** | $\ge 11$ | LRAT UNSAT $n_E = 8$ (`1` branch, `12` add steps), matching `LS(3, 4, 8)` non-existence |
| `(6, 2)` | $\le 11$ (companion) | $[5, 462]$ | Companion cyclic Witt `S(4, 5, 11)` pair independently verified (`|A0| = 330, |A1| = 132, ratio = 2/7`) |

*Why earlier fixed-facet searches missed `(3, 2, 8)`*: the discovered 24-list `(3, 2, 8)` extremizer has minimum avoiding transversal size $q = 5 < 6$, bare omission size $|B| = 3$, and maximal $\mathcal{A}_0$-free facet size $|F| = 4 > s = 3$.

---

## 3. Complete Certified LRAT Proof Table

Every UNSAT certificate below was independently verified by the pure-Python RUP/LRAT checker [`src/lrat_verify.py`](src/lrat_verify.py) (zero solver trust).

| Instance / Slice | Branches / Leaves | `add_steps` | `del_steps` | `total_hints` | Pure-Python `check_sec` |
|---|---:|---:|---:|---:|---:|
| `(3, 2, 4)` | `2` | `2` | `0` | `38` | `0.0118s` |
| `(3, 2, 5)` | `1` | `307` | `0` | `5,964` | `0.0158s` |
| `(3, 2, 6)` | `1` | `8,292` | `0` | `213,839` | `3.7404s` |
| `(3, 2, 7)` | `8` | `4,354` | `0` | `242,649` | `2.3046s` |
| `(3, 2, 8)` `\|A\| <= 23` | `10` | `148,910` | `7` | `16,818,979` | `100.9749s` |
| `(3, 3, 5..8)` `\|A\| <= 9` | `2 / 4 / 6 / 8` | `4 / 59 / 167 / 347` | `0` | `174 / 2,912 / 12,088 / 31,210` | `0.0094s..1.5517s` |
| `(4, 2, 5)` / `(4, 2, 6)` | `2 / 5` | `2 / 7` | `0` | `28 / 252` | `0.0033s` / `0.0273s` |
| `(4, 2, 7)` `\|A\| <= 34` | `8` | `191` | `0` | `10,095` | `0.5644s` |
| `(4, 3, 6)` / `(4, 3, 7)` / `(4, 3, 8)` | `2 / 5 / 8` | `3 / 153 / 11,085` | `0` | `119 / 8,307 / 660,119` | `0.0092s` / `0.1582s` / `7.3181s` |
| **`(4, 3, 9)` total (`q=3,4,5` + `q=6` can0..2)** | **`12`** | **`350,305`** | **`20`** | **`22,846,789`** | **`42.223s`** |
| `(4, 4, 6)` / `(4, 4, 7)` / `(4, 4, 8)` | `1 / 1 / 5` | `8 / 3,044 / 2,854` | `0` | `141 / 63,711 / 146,936` | `0.0023s` / `0.6342s` / `0.9489s` |
| `(4, 4, 9)` | `8` | `600,893` | `17` | `29,080,032` | `92.3594s` |
| `(4, 4, 10) q = 4` | `3` | `750` | `0` | `99,222` | `0.792s` |
| `(4, 4, 10) q = 5` | `3` | `28,577` | `0` | `2,404,810` | `4.414s` |
| `(4, 4, 10) q = 6, k1 = 0` | `7` | `397,703` | `3` | `26,280,474` | `44.093s` |
| `(4, 4, 10) q = 6, k1 = 1` | `31` | `2,015,687` | `14` | `123,756,942` | `571.956s` |
| `(4, 4, 10) q = 6, k1 = 2` (regenerated) | `7` | `898,803` | `56` | `77,311,084` | `190.11s` |
| **`(4, 4, 10) q = 7` (`q7_lrat_leaves/`)** | **`700`** | **`34,453,107`** | **`2,588`** | **`2,881,016,401`** | **`14,415.12s`** |
| **`(4, 4, 10)` GRAND TOTAL** | **`751`** | **`37,794,627`** | **`2,661`** | **`3,110,868,933`** | **`15,226.49s`** |
| `(5, 2, 6)` / `(5, 2, 7)` / `(5, 2, 8)` / `(5, 2, 9)` | `2 / 5 / 9 / 13` | `2 / 5 / 104 / 25,179` | `0` | `28 / 146 / 5,578 / 1,512,173` | `0.0097s..3.1738s` |
| `(5, 2, 10)` partial (`q = 2, 3, 4`) | `12` | `72,331` | `0` | `7,968,750` | `15.77s` |
| `(5, 5, 8)` | `1` | `12` | `0` | `1,150` | `0.0110s` |

At `(4, 4, 10) q = 7`, [`src/audit_q7_tree.py`](src/audit_q7_tree.py) independently verified all **261 internal Cube-and-Conquer split disjunctions** (`c0`: 43, `c1`: 68, `c2`: 37, `c3`: 113) by pure unit propagation across all **700 leaves** (`c0`: 104, `c1`: 184, `c2`: 127, `c3`: 285); see [`ENCODING.md`](ENCODING.md) and [`certificates/q7_split_tree_manifest.json`](certificates/q7_split_tree_manifest.json).

---

## 4. Exact Rational Witnesses

Independently checked from raw list families via exact `fractions.Fraction` minimal-transversal enumeration in [`src/verify_all_constructions.py`](src/verify_all_constructions.py) (with corresponding DIMACS SAT models stored in [`witnesses/`](witnesses/)):

1. **`(2, 2, 2)` (3 lists):**
   - `A0 = ['01']` (1 list)
   - `A1 = ['1+c0', '0+c1']` (2 lists)
   - `old_mins = 3`, `new_mins = 2`, $W_{\mathrm{old}} = 3/4$, $W_{\mathrm{new}} = 1/2$, ratio $= 2/3$.

2. **`(3, 3, 4)` `A_10` (10 lists):**
   - `A0 = ['012', '013', '023', '123']` (4 lists)
   - `A1 = ['02+c0', '13+c0', '01+c1', '23+c1', '12+c2', '03+c2']` (6 lists, 1-factorization of $K_4$)
   - `old_mins = 10`, `new_mins = 6`, $W_{\mathrm{old}} = 10/27$, $W_{\mathrm{new}} = 2/9$, ratio $= 3/5$.

3. **`(3, 2, 8)` Optimal 24-list extremizer (`|F| = 4 > s = 3`, discovered by complete SAT):**
   - `A0 = ['134', '234', '025', '035', '135', '045', '016', '136', '146', '346', '456', '027', '127', '147', '267', '367']` (16 lists)
   - `A1 = ['14+c0', '34+c0', '05+c0', '36+c0', '13+c1', '16+c1', '46+c1', '27+c1']` (8 lists)
   - `old_mins = 32` (16 avoiding + 16 hitting, all size 5; $|B| = 3$, $|F| = 4 > s$), `new_mins = 16`, $W_{\mathrm{old}} = 32/243$, $W_{\mathrm{new}} = 16/243$, ratio $= 1/2$.

4. **`(4, 2, 7)` Two-Disjoint-Fano-Planes 35-list extremizer (discovered by complete SAT):**
   - `A0 = ['0123', '0234', '1234', '0135', '1235', '0145', '0245', '1245', '0345', '0126', '0236', '0146', '1246', '0346', '1346', '0156', '0256', '1356', '2356', '2456', '3456']` (21 lists)
   - `A1 = ['023+c0', '124+c0', '135+c0', '045+c0', '016+c0', '346+c0', '256+c0', '123+c1', '034+c1', '015+c1', '245+c1', '026+c1', '146+c1', '356+c1']` (14 lists: two disjoint Steiner triple systems `S(2, 3, 7)` on 7 points, each covering all 21 pairs once)
   - `old_mins = 35`, `new_mins = 14` (all size 4; $|B| = 3$, $|F| = 4$), $W_{\mathrm{old}} = 35/256$, $W_{\mathrm{new}} = 7/128$, ratio $= 2/5$.

5. **`(6, 2, 11)` Cyclic Witt `S(4, 5, 11)` Pair (462 lists, from `higher-widths.md`):**
   - Two disjoint cyclic Steiner systems $S(4, 5, 11)$ (`66 + 66 = 132` marked 5-sets) plus the `330` 6-subsets whose complements are unmarked.
   - `old_mins = 462`, `new_mins = 132`, $W_{\mathrm{old}} = 77/7776$, $W_{\mathrm{new}} = 11/3888$, ratio $= 2/7$.

---

## 5. Bounded-List ($L = O(1)$) Conjecture 8.3 Refutations & Elementary Infinite Families

### Bounded-List Refutations (`src/verify_all_constructions.py`, `src/verify_blowup_bounds.py`)

1. **$L = 10$ for all $d = s \ge 11$ (explicit, non-GKLO):**
   Padding the 4 exterior points and 3 colors of `A_10` to balanced $s$-uniform lists gives 10-list families with exact twin-class weights strictly below $1 - e^{-1} \approx 0.632121$ (explicitly verified by exact `Fraction` enumeration for every $d = s \in \{11, \dots, 20\}$, e.g., $s = 11$: $11921/19049 \approx 0.625807$; $s = 12$: $3/5 = 0.600000$; $s = 13$: $2278953357/3609667469 \approx 0.631347$; $s = 20$: $4912/8027 \approx 0.611935$).

2. **General $(s_0, d_0)$ padded blowups at aspect ratio $t = d/s \in (0, 1]$:**
   Blowing up a sharp $(s_0, d_0)$ base family produces a constant-list-count ($L = O(1)$) family with asymptotic adjunction ratio
   $$
   R(s_0, d_0, t) \;=\; t - \frac{s_0 (d_0 - 1)}{d_0 (s_0 + d_0 - 1)}\, t^2.
   $$
   Comparing against the Conjecture 8.3 exponential threshold $1 - e^{-t}$:
   - **Padded `A_10` (`s_0 = 3, d_0 = 3, L = 10`, non-GKLO):** $R(3, 3, t) = t - \frac{2}{5} t^2 < 1 - e^{-t}$ for all $t \in (0.710070, 1]$.
   - **Padded `width_four(d = 3)` (`s_0 = 4, d_0 = 3, L = 2580`, non-GKLO):** $R(4, 3, t) = t - \frac{4}{9} t^2 < 1 - e^{-t}$ for all $t \in (0.364221, 0.75]$. Combined with `A_10`, explicit finite non-GKLO bases with $L \le 2580$ refute Conjecture 8.3 across **$t \in (0.364221, 1]$**.
   - **Padded GKLO `(6, 3)` base (`L = O(1)`):** $R(6, 3, t) = t - \frac{1}{2} t^2 < 1 - e^{-t}$ for **all $t \in (0, 0.5]$** (since $1 - e^{-t} = t - t^2/2 + t^3/6 - \dots > t - t^2/2$ for all $t > 0$; `(7, 3)` gives coefficient $14/27 > 1/2$, an $\Omega(t^2)$ strict gap). Thus $L = O(1)$ refutations cover the entire regime $t \in (0, 1]$, with $(0, 0.364221]$ currently using GKLO `(6, 3)` / `(7, 3)`.

### Elementary (Non-GKLO) Infinite Constructions (`src/check_elementary_families.py`)

- **`s = 2, d = 2` (Matching-cube):** `(2, 2, 2m)` with $|\mathcal{A}_0| = m$, $|\mathcal{A}_1| = 2$, $L = m + 2$ (verified directly for $m = 1, \dots, 5$).
- **`s = 3, d = 2, 3` (Affine & projective Steiner-2-design transport):** Transporting `cyclic(17)` ($d = 2, N = 17$) and `cyclic(31)` ($d = 3, N = 31$) onto every line of a linear space with constant line size yields infinite elementary families on:
  - `AG(m, 17)` ($N = 17^m$, $d = 2$; verified globally at $m = 2$: $N = 289$, `306` lines, ratio $= 1/2$);
  - `AG(m, 31)` ($N = 31^m$, $d = 3$; verified globally at $m = 2$: $N = 961$, `992` lines, ratio $= 3/5$);
  - `PG(m, 16)` ($N = (16^{m+1}-1)/15$, $d = 2$; verified at $m = 2$: $N = 273$, `273` lines of size `17`, unique line per pair).
- **`s = 4, d in {2, 3, 4}`:** Two-half Lu–Teirlinck large-set constructions ([`two-half-spectrum.md`](../../results/general-sharp-adjunction/structure/two-half-spectrum.md): all even $N \ge 14$ for $d = 2$, $\{18\} \cup \{\text{even } N \ge 22\}$ for $d = 3, 4$) and `PGL_2` subline lifts ([`projective-lines.md`](../../results/general-sharp-adjunction/structure/projective-lines.md): $N = q^m + 1$ for $q = 17$ and every odd prime power $q \ge 23$, unconditionally formalized at $q = 17$ in [`results/infinite-geometric-extremizers/`](../../results/infinite-geometric-extremizers/)).
- **`s` even / odd `r = s - 1`, `d = 2` (Complementary Steiner):** By [`complementary-rigidity.md`](../../results/general-sharp-adjunction/structure/complementary-rigidity.md), any two disjoint Steiner systems $S(r-1, r, 2r+1)$ yield a sharp $(r+1, 2, 2r+1)$ template ($r = 3$: Fano pair at `(4, 2, 7)`; $r = 5$: Witt `S(4, 5, 11)` pair at `(6, 2, 11)`).

---

## 6. Honest Open Gaps

1. **Incomplete `(5, 2, 10)` branches:** While `q = 2, 3, 4` (`12` branches) are certified UNSAT+LRAT, the 5 remaining branches `q = 5 (k1 = 1, 2, 3)` and `q = 6 (can0, can1)` timed out at `90s` in `src/check_5_2_10.py`, leaving $N(5, 2) \in \{10, 11\}$.
2. **Narrowing palette intervals:** Closing $N(4, 4) \in [11, 18]$ and $N(4, 3) \in [10, 18]$ (note $n_E = 18$ is minimal within the two-half template for $d \in \{3, 4\}$ by `two-half-spectrum.md`), as well as $N(5, 2) \in \{10, 11\}$.
3. **Global vs. fixed-$n_E$ list count $L(s, d)$:** Exact $L$ is certified at minimum palette for `(3, 2, 8)` ($L = 24$), `(4, 2, 7)` ($L = 35$), and `(3, 3, 4)` ($L = 10$, plus $L \ge 10$ for $n_E \le 8$), while the global minimums over all $n_E$ remain bounded in $L(3, 2) \in [5, 24]$, $L(3, 3) \in [7, 10]$, and $L(4, 2) \in [5, 35]$.
4. **Elementary non-GKLO constructions at higher widths / small $t$:** Finding an elementary (non-GKLO) infinite sharp family for $s \ge 5, d \ge 3$, or an explicit non-GKLO $L = O(1)$ base family covering $t \in (0, 0.364221]$.

---

## 7. Package Layout & Verification / Reproduction Instructions

```text
certificates/extremizer-complexity-lrat/
├── README.md                              # This overview
├── ENCODING.md                            # Exact CNF encoding, symmetry breaking & CnC audit
├── VERIFICATION_REPORT.md                 # Recorded command outputs, exit codes & corpus inventory
├── verify.sh                              # Self-contained end-to-end verification script
├── src/                                   # 16 clean, self-contained Python & C++17 source files
├── witnesses/                             # 8 exact DIMACS .model SAT witnesses
└── certificates/
    ├── small_certificates.tar.zst         # Git-contained bundle (171 small/medium .cnf/.lrat pairs)
    ├── CERTIFICATES_SHA256.txt            # Complete SHA-256 manifest of all 1,903 corpus files
    ├── q7_split_tree_manifest.json        # Complete JSON manifest (4 orbits, 261 splits, 700 leaves)
    └── RELEASE_ARCHIVES_SHA256.txt        # Exact filenames, sizes & SHA-256s of full release archives
```

### Standard Verification (Git-Contained Bundle, `< 1 minute`)

Prerequisites: `python3`, a C++17 compiler (`c++`), `zstd`, and `tar`.

```bash
cd certificates/extremizer-complexity-lrat
bash verify.sh
```

`verify.sh` compiles `src/cdcl_lrat2.cpp` into a temporary directory, runs 1-to-1 brute-force encoding equivalence (`src/validate_encoding.py`, `src/q_top_compact.py`), verifies all exact rational witnesses / elementary families / $L = O(1)$ bounds, runs 3 planted LRAT corruption negative controls, checks the `81 -> 4` canonical orbit reduction + `(4, 2, 7)` SAT positive control + `(4, 4, 9) q = 6` UNSAT negative control (`src/audit_q7_cnc.py`), verifies SHA-256 digests of all 8 witness `.model` files and every file in `certificates/small_certificates.tar.zst`, and independently verifies every extracted `.cnf`/`.lrat` pair with pure-Python `src/lrat_verify.py`.

### Full 23.9 GB Corpus Verification (GitHub Release `extremizer-complexity-lrat-v1`)

The complete 1,903-file corpus (`955` `.cnf`, `940` `.lrat` totaling 23.89 GB, `8` `.model`; 24.41 GB / 22.73 GiB combined uncompressed) is distributed as six `zstd`-compressed archives (4.57 GiB total, every archive `< 1.0 GiB`, well under the 1.5 GB cap) under GitHub Release tag **`extremizer-complexity-lrat-v1`**, with exact byte sizes and SHA-256 checksums recorded in [`certificates/RELEASE_ARCHIVES_SHA256.txt`](certificates/RELEASE_ARCHIVES_SHA256.txt):

- `lrat-corpus-non-q7.tar.zst` (`608.88 MiB`, 503 files: all 255 top-level `.cnf`, 240 `.lrat`, 8 `.model`)
- `lrat-corpus-q7-c0.tar.zst` (`760.69 MiB`, 208 files: `q7_lrat_leaves/c0_*`, canonical orbit `400`, 104 leaves)
- `lrat-corpus-q7-c1.tar.zst` (`977.71 MiB`, 368 files: `q7_lrat_leaves/c1_*`, canonical orbit `310`, 184 leaves)
- `lrat-corpus-q7-c2.tar.zst` (`734.30 MiB`, 254 files: `q7_lrat_leaves/c2_*`, canonical orbit `220`, 127 leaves)
- `lrat-corpus-q7-c3-part1.tar.zst` (`783.72 MiB`, 388 files: `q7_lrat_leaves/c3_*` part 1, canonical orbit `211`, 194 leaves)
- `lrat-corpus-q7-c3-part2.tar.zst` (`812.27 MiB`, 182 files: `q7_lrat_leaves/c3_*` part 2, canonical orbit `211`, 91 leaves)

To verify the full corpus after downloading all six release archives into `./release_archives`:

```bash
# 1. Verify archive SHA-256 checksums
(cd release_archives && grep -v '^#' ../certificates/RELEASE_ARCHIVES_SHA256.txt | shasum -a 256 -c -)

# 2. Extract all six archives into a single corpus directory
mkdir -p ./extracted_corpus
for arc in release_archives/lrat-corpus-*.tar.zst; do
  zstd -dc "$arc" | tar -xf - -C ./extracted_corpus
done

# 3. Verify all 1,903 SHA-256 checksums, audit all 261 q=7 UP splits + 700 leaves,
#    and independently check all 940 LRAT proofs with pure-Python src/lrat_verify.py
bash verify.sh --full-corpus ./extracted_corpus --workers 8
```
