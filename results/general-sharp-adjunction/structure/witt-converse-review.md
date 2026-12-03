# Recovering the Steiner system from a three-marker complementary-facet extremizer

**Verdict.** Let E have 2r+1 points, let D have three markers, and suppose r≥2 is even. Partition the r-sets into marked and bare sets. Suppose the designated (r+1)-facets are exactly the complements of marks, every facet contains a unique marked r-face, and every bare r-set lies in exactly one facet of each marker color. Assume each facet carries the color of its unique marked face, as in the adjunction construction. Then the structured data recover a **unique** Steiner system S(r+1,r+2,2r+4) on E∪D inducing the template. Together with `witt-review.md` this is an equivalence with Steiner systems equipped with the distinguished triple D. It concerns this specified complementary-facet class of instances.

## Shadow calculation

Let A be the disjointness adjacency matrix on the r-sets and U the inclusion matrix from (r−1)-sets to r-sets. Thus A²=I+UᵀU by counting common disjoint neighbors. Color a mark P provisionally by its complementary facet E ∖ P. The marks induce a matching: all marks disjoint from P are precisely the marked faces of that one facet. A bare r-set has one disjoint mark of each color.

For the difference x of two color indicator vectors, Ax is zero on bare sets, while on marks it is x evaluated at the matching partner. Thus ‖Ax‖=‖x‖ and Ux=0. Summing down gives zero shadow differences also at every rank below r−1. Inclusion–exclusion over the elements of an r-set then gives Ax=(−1)ʳx. For even r, matched marks have equal colors, so the provisional colors agree with the original colors of the marked lists. Two marks of the same color cannot share an (r−1)-face: the unique r-set disjoint from their union would be adjacent to both, violating uniqueness at either a marked or a bare vertex.

Let M denote the set of all marks, using 1_M for its indicator. Every (r−1)-face has the same number of extensions of each color by Ux=0, and these numbers are zero or one by the preceding paragraph. Write L for the holes having zero. Then U1_M=3(1−1_L), and A1_M=3·1−2·1_M. Applying A a second time and using A²=I+UᵀU and Uᵀ1=r·1 yields

    Uᵀ1_L = 1−1_M.

Thus every bare r-set contains exactly one hole, and a marked r-set has none. Two holes sharing an (r−2)-face would produce two holes in their r-set union. The proportion of marked r-sets is 3/(r+3), either by counting mark–bare incidences or by summing A1_M. Every hole extends to r+2 r-sets, all bare and each counted once. Hence

    |L| = r C(2r+1,r)/((r+2)(r+3)),     (r−1)|L| = C(2r+1,r−2).

The (r−2)-faces of distinct holes are disjoint as families; the equality counts every (r−2)-set. Thus L is an S(r−2,r−1,2r+1), with the incidence definition also applying to empty faces at r=2.

## The unique extension

Take as blocks H∪D and E ∖ H for each hole H. For each mark P take P∪(D ∖ {c(P)}) and (E ∖ P)∪{c(P)}. These are all (r+2)-sets. Check an (r+1)-subset X of E∪D by its number of markers.

- **Zero.** Its exterior complement is an r-set R. If R is bare, its unique hole gives the unique block E ∖ H extending X. If R is marked, it contains no hole and X+c(R) is the unique extension.
- **One.** Write X=R+c. If R is bare, its one disjoint mark of color c gives the unique block. If R is marked, the two-marker block with exterior part R extends X precisely when c≠c(R). Its unique disjoint mark has color c(R), giving a one-marker block precisely in the other case.
- **Two.** Write X=K∪(D ∖ {c}) with |K|=r−1. If K is a hole, the sole extension is K∪D. Otherwise there is precisely one c-mark through K and thus one two-marker block.
- **Three.** The r−2 exterior points of X lie in one hole. Its union with D is the sole extending block.

The resulting design induces the prescribed marked lists and facets. Conversely, in any inducing design the two-marker blocks are forced by the marks. An exterior (r−1)-set K belongs to a three-marker block K∪D exactly if K is a hole, by the unique extension of K with any two markers. The zero- and one-marker blocks are the complements of the three- and two-marker blocks. Indeed every such design is complement-closed: in a (k−1)-design with even block size k, two equal complementary halves contain the same number of blocks by inclusion–exclusion, as proved in `witt-review.md`. Here each half has size k=r+2. This proves uniqueness as a labeled design on the specified E∪D. Complements and unique extension on these parameters are classical in design theory. [Mendelsohn, *A theorem on Steiner systems*](https://doi.org/10.4153/CJM-1970-117-0)

The usual derived block count also gives a necessary arithmetic condition. If a proper prime factor ℓ divides r+3, the number of W-blocks through a fixed set of size r+2−ℓ is C(r+ℓ+2,ℓ−1)/ℓ. Its numerator is one modulo ℓ. Thus r+3 must be prime. This is a necessary design condition, not an existence assertion.

## Two markers

With d≥2 in the same complementary-facet setting, the identical calculation gives U1_M=d(1−1_L), A1_M=d·1−(d−1)1_M and

    Uᵀ1_L = (d−2)(1−1_M).

For d=2 there are no holes, and each color class is an S(r−1,r,2r+1). The parity condition forces r odd. Conversely, let C₁,C₂ be two disjoint Steiner systems with these parameters, for any positive odd r. For either class C, the down-shadow of its indicator equals one everywhere. Every lower shadow is accordingly constant at its own rank. Inclusion–exclusion thus expresses A1_C as a constant vector minus 1_C because (−1)ʳ=−1. A double count gives the class density 1/(r+2), so averaging gives A1_C=1−1_C. Each mark has exactly one disjoint mark, of the other class. Each bare r-set has one disjoint mark of each class. Mark the old lists according to their class, and color each complementary facet by the class of its one marked face. Each (r−1)-set has r+2 extensions, only two marked, ensuring both the bare extension property and the exclusion of free (r+2)-sets. This proves the corresponding two-marker equivalence. The complementary-facet colors on the two classes exchange their names relative to the old marked lists. For r=3, a concrete pair consists of the translation orbits of {0,1,3} and its negative in Z/7: each is a Fano plane by its six distinct directed differences, and the two orbits are disjoint.

## Intrinsic scope for self-blocking families

Suppose s=r+1≥3, 2≤d≤s, |E|=2r+1 and the s-uniform old family is sharp and literally self-blocking, A=b(A). Each old minimal transversal has size s. An unmarked r-set R makes E ∖ R an avoiding hitting set of size s, since purely exterior lists have size s and R contains no (s−1)-point marked petal. Minimalizing cannot remove any point, because the resulting minimal transversal still has size s. Conversely the complement of any avoiding minimal transversal is such an unmarked r-set. Thus the bare omissions are precisely the unmarked r-sets. Since A equals its blocker, the pure old lists are exactly their complements. By the equality core characterization every maximal A₀-free set is the complement of a core of size s−1, hence has size s. Therefore every missing exterior s-set is such a facet, and these are precisely the complements of the marked r-sets. Each marked P+c belongs to b(A), so P is itself a core and E ∖ P has facet color c.

Conversely, in the complementary-facet template the old pure lists and the old avoiding minimal transversals coincide. For a mark P the meeting transversal is P plus the color of its complementary facet. For even r this equals its old marker and the family is self-blocking. For odd r the two colors swap and the two families differ on every mark. Thus all self-blocking *sharp* instances at (s,d,|E|)=(5,3,9) yield W₁₂ with a specified triple and are isomorphic, by uniqueness of W₁₂ and transitivity of M₁₂ on triples. The sharpness hypothesis is essential.

If E is an ambient exterior palette padded by an unused point x, the same proof still applies. No minimal transversal contains x, so every bare omission contains x. No mark contains x. Thus precisely the r-sets avoiding x are marked. A bare r-set then has all r+1 disjoint neighbors marked, forcing d=r+1=s. Every other exterior point belongs to a mark, so at most one exterior point is unused. At (5,3) the scope is unaffected by whether the nine-point palette counts unused exterior points. At (3,3) the standard four-point exterior matching construction padded by one unused point illustrates why the distinction matters in general.
