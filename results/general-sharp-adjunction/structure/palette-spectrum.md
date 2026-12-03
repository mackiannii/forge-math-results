# A quadratic bound for the exterior palette and its equality cases

Assume `2 ≤ d ≤ s` and equality in the weighted adjunction bound. Let `E` be the set of old colors outside `D`, with `N=|E|`. Fix a size `k` of an avoiding old minimal transversal. Write `j=k−1` and `h=N−s`. For every such layer,

\[
 s-1\le j(h+2-j),\qquad N\ge s-2+\lceil2\sqrt{s-1}\rceil.
\]

The bound holds uniformly in `d`. In particular even with two markers the minimum exterior palette exceeds the old list width by an unbounded amount. The separate exchange proof gives a direct counting argument. The incidence argument below gives a restriction on equality in the first inequality.

## Incidence proof

A *core of color c* is the exterior part `C` of an old minimal transversal `C+c`. The general equality criterion implies that a core has a unique color and misses exactly one old list `P+c`. Its petal `P` has size `s−1` and is disjoint from `C`. The avoiding transversals containing `C` are exactly `C+y` for `y∈P`. Every avoiding `Q` has precisely one core `Q−x` of each marker color. In particular every occurring layer has a core of each color.

Fix two colors. Give their `j`-cores values `+1` and `−1`, respectively, and assign zero to all other `j`-sets. Denote the resulting nonzero vector by `f`. Define `Uf(X)` to be the sum of `f` over the `j`-subsets of a `(j+1)`-set `X`, and `Lf(K)` to be the sum of `f` over the `j`-sets containing the `(j−1)`-set `K`. These are unweighted incidence operators on all subsets of the indicated ranks. Direct double counting gives

\[
 \|Uf\|^2=(N-2j)\|f\|^2+\|Lf\|^2.
\]

In both squared sums distinct `j`-sets have cross coefficient two when they meet in `j−1` points, zero otherwise. The diagonal multiplicities are `N−j` and `j`. On every avoiding `(j+1)`-set, `Uf` vanishes by the color-exchange rule. Each signed `j`-core has exactly `s−1` avoiding extensions and `b=N−j−(s−1)=h+1−j` other extensions. Apply Cauchy–Schwarz on the `j+1` faces of each other `(j+1)`-set. Summing yields

\[
 (N-2j)\|f\|^2\le\|Uf\|^2\le (j+1)b\|f\|^2.
\]

Rearrangement proves the rank bound. With `p=b+1` it reads `s−1≤jp` with `j+p=h+2`. The arithmetic–geometric mean inequality gives the exterior palette bound. The general exchange argument also gives `j≥d−1` and `p≥1`.

## Steiner systems forced at equality

Suppose `s−1=jp`. Fix a `j`-core `C` of the positive color and put `F=E∖P`, so `|F|=j+p−1`. For `x∈F∖C`, `C+x` still misses the list `P+c`. Hence it is a nonavoiding extension counted on the right of the incidence estimate. Equality forces equality in each Cauchy–Schwarz inequality. Since `f(C)=1`, every `j`-subset of `C+x` has value one. Each such subset is disjoint from `P`, so the same list is its unique missed list. By single-point replacements and connectivity of the `j`-subsets of `F`, every `j`-subset of `F` is a core of this color and misses exactly this list. This includes `p=1`, when `F=C`.

Fix any `y∈P` and another marker `c'`. For each `j`-subset `J` of `F`, the set `J+y` is an avoiding transversal. Its unique `c'`-core is `K+y` for exactly one `(j−1)`-face `K` of `J`. Consequently the sets

\[
 \{F\setminus K: K\in\tbinom F{j-1},\ (K\cup\{y\})\text{ is a core of color }c'\}
\]

constitute a Steiner system `S(p−1,p,j+p−1)`. To see this, complement a fixed `j`-set `J` in `F`. Its `(p−1)`-point complement has precisely one of the displayed blocks over it. For `p=1` this means a single singleton block.

**Arithmetic consequence.** Every prime factor of `j` exceeds `p`. If a prime `l` divides `j` with `l≤p`, count the blocks through a fixed set of size `p−l`. The Steiner incidence formula gives `binom(j+l−1,l−1)/l`, which must be integral. Its numerator is congruent to 1 modulo `l`, by multiplying `(j+i)/i` for `1≤i<l` modulo `l`. This is a contradiction.

In particular, if `s=m²+1` with `m≥2`, every sharp instance has `N≥s+2m−1`. Indeed `h=2m−2` would give `j+p=2m` and `jp≥m²`. This forces `j=p=m` and equality at rank `j`, which violates the prime-factor condition. For `s−1=m(m+1)` and `m≥2`, attainment with `h=2m−1` requires `j=m+1`, `p=m` and `m+1` prime. These are necessary conditions. The existence of the stated local designs alone does not provide sharp instances.

The inclusion-matrix identity and Steiner divisibility are classical. The deductions for weighted adjunction use equality in the charging argument of [Allagan et al., Lemma 7.9](https://arxiv.org/html/2612.00371v1). These results are ordinary mathematical proofs.
