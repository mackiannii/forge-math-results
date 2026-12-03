# Affine-plane versions of the adjunction construction

Take the `q²` points of AG(2,q) as outside colors and the `q+1` directions as inside colors D. Complete every affine line by its direction to make an old list. Two choices for the remaining old lists agree at q=3 and differ at q=4.

**Allow every nonline `(q+1)`-set as an outside list.** Here “nonline” means that it contains no whole affine line. For q≥3 the free `(q+1)`-sets are precisely the `f=q(q+1)(q²−q)` sets formed by a line and a point off the line. There cannot be two lines in such a set because their union has size at least `2q−1>q+1` for every q≥3. A `(q+2)`-set cannot have all its `(q+1)`-subsets contain lines. For q≥4 its size is smaller than the union of two distinct lines. One line cannot survive deleting a point on it. For q=3 the only exceptional candidate is a pair of meeting lines of size five; deleting their intersection leaves no line. A third line in that five-set would meet the first two in at most two points. This proves that larger outside omissions cannot be free.

The `b=binom(q²,q)−q(q+1)` nonline q-sets are the maximal outside omissions demanding no direction. Every smaller omission extends to one of these: take any q-extension; if this is a line, replace a point outside the initial set by a point off the line. Each free `(q+1)`-set demands the direction of its unique line. Consequently the old blocker consists of b avoiding and f meeting transversals, all of size `q²−q`. For a given avoiding omission Z, the extension by direction c is nonminimal exactly when Z contains `q−1` points of a c-line. In this case the line and its missing point are unique, since distinct c-lines are disjoint and `2(q−1)>q`. Each facet has exactly q bare q-faces obtained by deleting a line point. Thus there are `qf` successful pairs `(Z,c)` and `(q+1)b−qf` genuinely new transversals of size `q²−q+1`.

It follows that the ratio is

    1 − q f / ((q+1)(b+f)).

When q≥4 a nonline q-set cannot contain `q−1` points from each of two different lines. Such subsets share at least q−2≥2 points, whereas two distinct lines meet in at most one. Therefore `q f ≤ b` and the ratio exceeds `q/(q+1)`, hence `1−exp(−1)`. This is a geometric obstruction to eliminating all new transversals while retaining these bare sets and one-line facets. Changing the pure lists can change the blocker. The argument does not prohibit general changes of that kind.

**Literal `(q+1)`-arcs.** Here a pure outside list is a `(q+1)`-set with no three collinear. Exhaustive computation in `checks/affine_arcs.py` gives the following exact counts. It constructs every affine line, generates the relevant pure lists, and takes the union of required directions for each possible omitted outside subset Z. Heredity permits a single-point check for maximal Z at fixed retained direction set. Removing any one retained direction checks its minimality. At q=4 the field multiplication uses `t²+t+1=0` over F₂.

| q | Pure outside lists | Old minimal sizes (count) | New minimal sizes (count) | Ratio |
|---|---:|---|---|---:|
| 3, either choice | 54 | 6 (144) | 6 (72), 7 (72) | 5/8 |
| 4, arcs | 288 | 8 (120), 9 (30), 10 (1360), 11 (160) | 9 (630), 10 (960), 11 (1200) | 725/757 |
| 5, literal arcs | 1,000 | 14 (129000), 15 (198600), 16 (24000) | 14 (3000), 15 (855000), 16 (522600) | 9601/9766 |
| 4, no whole line | 4,128 | 12 (2,040) | 12 (240), 13 (8,040) | 77/85 |

`python3 checks/affine_arcs.py` exited 0. The separate C++ census `checks/affine_order_five.cpp` checked all 2²⁵ outside omissions for the literal q=5 model (exit 0). It found 4,178,316 free outside omissions and 1,254,600 new minimal transversals after adjoining D. The finite computations give no uniform classification for q≥7. Reproducing the q=3 count alone gives no infinite family of exponential-bound violations.
