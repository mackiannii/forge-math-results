# A quadratic incidence bound on the width of a sharp instance

Let A be a finite family of s-element lists, 2≤d=|D|≤s, E=(⋃A) ∖ D, N=|E|, and h=N−s. If the adjunction factor d/(s+d−1) is attained, then

    s−1 ≤ floor((h+2)²/4),
    N ≥ s−2 + ceil(2√(s−1)).

In particular the exterior palette excess must grow at least on the order of √s, uniformly for all d≥2. The proof uses the independently reviewed equality criterion and finite degree counting.

An avoiding transversal is an old minimal hitting set disjoint from D. A core C is obtained by deleting the sole marker from a meeting old minimal transversal. Its color is that marker, uniquely determined by C. Every core has exactly s−1 avoiding extensions C+y. Write k for the size of any avoiding transversal Q. It contains one distinct core of size k−1 for each color and no other cores. There is at least one such Q, and k≥d≥2.

Set r=k−1. Each core of size r has exactly b=N−r−(s−1)=h+1−r exterior vertices outside the core whose addition does not give an avoiding transversal. For a fixed (r−1)-set S and fixed color c, let M comprise all the exterior x such that S+x is a c-colored core. Then |M|≤b+1. If x,y are distinct elements of M, the set S+x+y cannot be an avoiding transversal because it contains two c-colored cores. For each x∈M all |M|−1 other choices are among the b bad extensions of S+x.

Fix a core C of size r and a different color c. For each of its s−1 good extension points y, the avoiding transversal C+y contains one c-colored core. This core is obtained by removing some x∈C, since C itself has a different color. For each fixed x these distinct y give c-colored cores above S=C ∖ {x}. There are at most b+1 of them. There are r choices of x. Consequently

    s−1 ≤ r(b+1) = r(h+2−r) ≤ floor((h+2)²/4).

This applies separately to every size of avoiding transversal. More precisely, every such r satisfies h ≥ r−2+ceil((s−1)/r) and r≥d−1. No regularity of sizes across an instance is needed. The bound is exact at s=d=2 and at s=d=3 on their minimum palettes. General asymptotic optimality of the square-root rate remains open.

The proposed simultaneous Ramsey proof is also sound. All exterior (h+2)-sets hit every old list, because their exterior complement has only s−2 elements while every old list contains at least s−1 exterior elements. Each contains an avoiding minimal Q and 1≤|Q|−1≤h+1. Color its cores for a fixed marker red and all other subsets blue. On the (|Q|−1)-level within Q both colors occur, by distinctive core colors on the exchanges. Thus no (h+2)-set is homogeneous on every individual rank. The Ramsey upper bound on N at fixed h follows, including h=0. The explicit inequality above gives N≤h+1+floor((h+2)²/4) directly.

## Equality in the bound at a fixed rank

Write j=k−1 and p=h+2−j. Then p≥1, the inequality is s−1≤jp, and a j-core C has p−1 bad extension points. Suppose s−1=jp. Each of the j bins of the proof for C and a different color c has maximal size p. Thus every (j−1)-face K of C has exactly p core extensions of color c. For C's own color apply the same statement to a c-colored core through K, using C's color as the different color. It follows that every color has exactly p core extensions at every such K.

Let B_C be the p−1 bad extension points of C. For K=C ∖ {x}, the p−1 alternative cores K+z of C's own color force z∈B_C, by uniqueness of the associated color within an avoiding extension. They therefore occur for precisely all z∈B_C. For C′=K+z, the same p alternatives at K give B_C′=(B_C ∖ {z}) ∪ {x}. Consequently F=C∪B_C=C′∪B_C′ is preserved by these single exchanges. Connectivity of single exchanges within the (j+p−1)-set F shows that *all* its j-subsets are cores of C's color and have good extension set E ∖ F. These cores all miss the same petal E ∖ F.

Fix y∈E ∖ F and a color c′ different from C's color. Form on F the blocks F ∖ K, where |K|=j−1 and K+y is a c′-core. These are p-sets. Every (p−1)-subset U⊂F has j-set complement C₀=F ∖ U. The avoiding C₀+y contains precisely one c′-core, necessarily K+y with K⊂C₀. Thus exactly one block contains U. This is a Steiner system S(p−1,p,j+p−1), with the usual incidence interpretation at p=1. For a prime ℓ dividing j with ℓ≤p, count blocks through a fixed (p−ℓ)-set. The number must be C(j+ℓ−1,ℓ−1)/ℓ. Its numerator is 1 modulo ℓ, an impossibility. Hence every prime divisor of j exceeds p.

There is a direct necessary numerical condition when j≥2. For each (j−1)-subset K⊂F, let T_K be the set of y such that K+y is a c′-core. This set has p points, all in E ∖ F because every j-subset in F has the original color. Whenever K and K′ have j-set union C₀, their T-sets are disjoint by uniqueness for C₀+y. Extend one fixed (j−2)-set inside F in its p+1 ways to a (j−1)-set. The p+1 resulting T-sets are disjoint and lie in the jp-point set E ∖ F. Thus j≥p+1.

In particular, if s=m²+1 with m≥2, the palette N=s+2m−2 is impossible: h=2m−2 forces j=p=m for every active rank, by the unique maximizer of j(2m−j). This contradicts j≥p+1. Therefore N≥s+2m−1 in this infinite sequence of widths. The equality and divisibility deductions above use only the incidence argument, independently of any spectral version of the rank bound.
