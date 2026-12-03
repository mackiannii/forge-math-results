# No choice of exterior four-lists makes the direction-marked affine plane of order three sharp

Let E be the nine points of AG(2,3) and D its four directions. The old family A contains the twelve lists L ∪ {dir(L)}, one for each entire affine line L. Its other lists form an arbitrary subfamily of the four-subsets of E. Then

    W₄(A ∪ {D}) / W₄(A) > 4/7.

The conclusion permits every possible choice of the exterior lists, including the empty choice.

## Why equality would require four exchanges

Here is the needed part of the equality argument at general width s and d=|D|>1. Write W and V for the old and new weights, H for the old weight meeting D, t=d/s, and L for the total weight of the nonminimal extensions Q ∪ {c} of old minimal transversals Q avoiding D, with c ∈ D. The proof of Lemma 7.9 gives

    V = H + t(W−H) − L,    V ≥ H,    L ≤ (1−1/s)H.

Equality at V/W=d/(s+d−1) forces V=H and L=(1−1/s)H, since t−1/s>0. Thus every such Q ∪ {c} contains a proper old minimal transversal T meeting D at c. Charge its weight to one such T. To see the claim about T, take a proper minimal hitting subset of Q ∪ {c} for the augmented family. It must contain c, and any proper old hitting subset missing c would be a proper subset of the old minimal Q. [Allagan et al., proof of Lemma 7.9](https://arxiv.org/html/2612.00371v1)

Fix a recipient T and put C=T ∖ {c}. The charge to T is at most 1/s times the total old weight of the avoiding Q containing C. This weight plus the weight of T is at most s^{−|C|}. Indeed, branch from C by choosing any old unhit list and adding each element as one of s children, stopping once all lists are hit. The leaf weights, counted with their multiplicities, sum to s^{−|C|}. Every minimal transversal containing C occurs at least once, by always selecting an entry in the desired transversal. Since each receiver has charge at most (1−1/s)s^{−|T|}, equality of the total L forces the local bounds to be equalities. For every such tree all its leaves must therefore be minimal and counted by the bound.

Since T is minimal, C misses at least one old list, and every such list contains c. If it missed two distinct lists P and P′, branch first on P and select y ∈ P ∖ P′, then branch on P′ and select c. Both choices are valid, y ≠ c, and the resulting leaf contains T properly. This contradiction proves that C misses a unique list P, which here must be a direction-marked line. Any avoiding Q assigned to T contains a point x of P ∖ {c}. Since C+x already hits all old lists, its containment in the old minimal Q implies Q=C+x.

An avoiding minimal Q exists in this affine model because E hits every old list and can be reduced to a minimal subset. For this Q put B=E ∖ Q. It contains no full line. For every direction c the preceding paragraphs yield x ∈ Q such that B+x contains exactly one entire affine line, and that line has direction c. In particular B contains a pair in direction c.

## The geometry of order three

If five chosen points contained no line, then each of the three parallel lines in a fixed direction would contain at most two of them. Their multiplicities would be 2,2,1. Hence the five points would determine at most two pairs in each direction, giving at most eight pairs. There are ten pairs. Thus |B|≤4. Since B determines all four directions it needs at least four points. Hence |B|=4.

Fix a direction c and use its exchange x. The five-set B+x contains a line L of direction c and two points u,v off L. The line uv must be parallel to L. Otherwise its intersection with L is a third point on uv in B+x, producing a second entire line. Since B contains no line, x lies on L. Thus B contains two points of L and the two points u,v on a parallel line. It determines two pairs of direction c. This applies to every c and requires eight pairs in the four-set B, which has only six. Equality is impossible. The lower bound in Lemma 7.9 now gives strict inequality.

## A necessary condition at arbitrary order

At order q ≥ 3 the same saturation proof implies that each old avoiding omission B is line-free. For every direction c some c-line contains q−1 of its points and can be completed in B by its one missing point without completing any other line. In particular C(|B|,2) ≥ (q+1)C(q−1,2), by counting pairs in those lines. There is also a condition at every *receiving* core C whose unique missed list is L ∪ {c}. Its omission F=E ∖ C contains precisely the full line L. For each x ∈ L the avoiding transversal C+x is minimal, since all the first-level leaves of the saturated tree are minimal. Hence B=F−x satisfies the directional condition just proved. For any e≠c the set F contains at least two distinct e-lines with exactly q−1 points in F. Otherwise choose x at the intersection of L with the unique such line; then B cannot nearly complete an e-line. Every affine line occurs as a receiving omission's unique full line under equality: the old hitting set (E ∖ L) ∪ {c} hits all lists and has c as its only point on L ∪ {c}; any minimal subset retains c and receives full charge by equality.

The argument bounding |B| by four uses that a whole line has three points. For q>3, a pair on a line and its intersection with L need not fill that line, so the five-point classification and its contradiction do not transfer. The conditions above are necessary at larger orders. The strict theorem proved here is for q=3.
