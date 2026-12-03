# Explicit sharp width-four examples on projective lines

For each integer m ≥ 1 and d ∈ {2,3,4}, take an outside palette E of size N = 17ᵐ + 1 and d additional colors in D. There is a family A of four-element lists with

    W₄(A ∪ {D}) / W₄(A) = d/(d+3).

All minimal hitting sets on either side have size N−3. This gives unbounded outside palettes at each of the three sharp ratios 2/5, 1/2, and 4/7.

## Classical circle design

Let K = GF(q) and L = GF(qᵐ), where q is any prime power and m ≥ 1. The points are E = P¹(L). Take as circles the distinct images of P¹(K) under PGL₂(L). Each circle has q+1 points. Every three distinct points lie on exactly one circle.

To see this, order the triple. A unique projective map g over L sends (∞,0,1) to that triple. Indeed representatives of any two distinct target points form a basis, and the third one has both coordinates nonzero in this basis. Scaling the two basis vectors gives the desired linear map, uniquely up to a common scalar. Its image of P¹(K) supplies a circle. If u(P¹(K)) contains the same ordered triple, the preimages under u are an ordered triple of distinct K-points. The projective map h sending (∞,0,1) to those preimages belongs to PGL₂(K). Then uh = g, so u(P¹(K)) = g(P¹(K)).

Thus any two distinct circles have at most two common points. There are C(qᵐ+1,3)/C(q+1,3) circles. The nontrivial design for q ≥ 3 and m ≥ 2 appears in Michael Huber, *The Classification of Flag-Transitive Steiner 3-Designs*, Main Theorem (2). The PGL construction works for every m. The theorem's separate PSL case imposes an odd-exponent restriction. For m = 1 there is one circle. For q = 2 every triple is a circle. [Huber, Main Theorem (2)](https://arxiv.org/html/math/0401350v1)

## Data on a single 18-point circle

Take q = 17. Split the circle into two nine-point halves. Fix a partition of the triples of a nine-point set into seven Steiner triple systems, numbered 0 through 6. Each system has twelve triples and covers each pair once. The accompanying `checks/width_four.py` constructs one such partition and checks its defining incidences exactly. Use copies of the partition on both halves. Within each half index the nine points 0 through 8.

Mark the 168 triples contained in one half. Give a mark color i modulo d when it lies in system i. The other 648 triples are bare. For each point x and each color c, list in increasing order the systems with index i ≡ c (mod d) on the opposite half. If this list has length k, use system number x mod k in this zero-based list. Designate the twelve four-point sets consisting of x and a triple of that chosen system as facets of color c.

Each facet has one marked face, whose color agrees with that of the facet, and three bare faces. Given a bare triple, its distribution 2+1 uniquely specifies an opposite pair and a point x. For each color the chosen system for x has exactly one triple through that pair, giving exactly one extension of the bare triple to a facet of that color. Each marked triple lies in at least one facet. In fact each system of its color is selected by some opposite point, since k ≤ 7 ≤ 9. A marked triple may extend to multiple facets. Only its existence in at least one facet is used below. Each pair belongs to a bare triple, by choosing a third point so that both halves occur.

No five-set has all four-faces designated. If four of its points are on the same side, these four fail the required 3+1 split. Otherwise the five-set has a 3+2 split and contains a 2+2 four-set. There are 216d facets, by counting the three bare faces per facet and the d occurrences of each bare triple.

## Assemble the circles and classify the blockers

Choose any bijection from each circle to the 18-point template. Fix the same color names in D across all circles. Assign types to triples and designate facets by these bijections. Each triple receives its type exactly once. Every global facet containing a given triple comes from that triple's unique circle. If all the four-subsets of some five-set were designated, their defining circles would all coincide, since each two of those four-subsets share a triple. The local five-set obstruction rules this out. Each pair anywhere in E belongs to a circle, by extending it to a triple, and hence to a bare triple in that circle.

Include as old lists all four-subsets of E except designated facets. For each marked triple P also include P ∪ {c(P)}. Given a candidate hitting set T, write Z = E ∖ T and I = D ∩ T. The criterion for hitting every old list is that Z contains no forbidden four-set and I includes all colors on marked triples in Z. The five-point obstruction gives |Z| ≤ 4.

For |Z| ≤ 2, extend Z to a bare triple B. Then E ∖ B is a proper subset of T which still hits all old lists. For |Z| = 3 with Z bare, the only minimal option is E ∖ Z. Enlarging Z would put a facet with a marked face, or a forbidden four-set, inside the omission. For |Z| = 3 with Z marked, extend it to any facet F. Then (E ∖ F) ∪ {c(Z)} is a proper hitting subset of T. Finally |Z| = 4 forces Z to be a facet F. The unique minimal option is (E ∖ F) ∪ {c(F)}. Its inside point is necessary for the marked list and any enlarged omission contains a forbidden four-set. These are all the old minimal transversals.

On adding D, every facet transversal persists. A hitting set containing an old avoiding transversal E ∖ B must now contain a point c of D. The facet F of color c through B yields (E ∖ F) ∪ {c} as a subset. This proves that precisely the facet transversals remain minimal.

If b = C(N,3)/816, the two weights are b(648+216d)4^{−(N−3)} and b(216d)4^{−(N−3)}, respectively. Their quotient is d/(d+3).

The projective-line designs are classical. The calculation uses the independently checked 18-point incidence pattern and the written blocker classification. The general subfield argument applies to every prime power q. Transporting this specific sharpness construction requires circles of size 18. No design-existence threshold enters the argument.

## Variable base field and a direct arithmetic progression construction

There is a stronger uniform version of the two-half construction. Let n ≥ 9 satisfy n ≡ 1 or 3 (mod 6). Lu and Teirlinck's large-set theorem supplies a partition of all triples on n points into n−2 Steiner triple systems. The number of systems follows by dividing C(n,3) by n(n−1)/6. [Teirlinck, completion of the large-set spectrum](https://www.sciencedirect.com/science/article/pii/009731659190053J)

Split any palette of 2n outside points into two halves of size n. Apply the incidence construction above with the n−2 systems in place of seven, and points indexed 0 through n−1. For 2 ≤ d ≤ 4 every color has at least one system and at most n−2 systems. Hence all the systems of each color occur in the assignments on the other half. Every mixed triple still has exactly one facet per color. Every pure triple extends to a facet, and the 3+1 split and the five-point obstruction are unchanged. The number of bare triples is 2n C(n,2) and the number of facets is d times this divided by three. The blocker proof gives exactly the same ratio d/(d+3). In particular all N ≥ 18 with N ≡ 2 or 6 (mod 12) work directly, with no geometric lift.

If q ≥ 17 is any prime power with q ≡ 1 or 5 (mod 12), then n = (q+1)/2 is an admissible half size. On P¹(GF(qᵐ)) one can put the corresponding 2n-point pattern in every subfield circle. For every m ≥ 1 and d ∈ {2,3,4}, the same proof then gives sharpness at N = qᵐ+1. The Lu–Teirlinck theorem supplies the local systems in this full statement. At q=17 the exact finite certificate suffices.
