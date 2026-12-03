# Spectral classification when the facets are the complements of the marks

Let \(r\ge2,\ 2\le d\le r+1\), and \(|E|=2r+1\). Take a family \(M\subseteq\binom Er\) of marked sets, and designate as facets exactly the sets \(E\setminus P\) for \(P\in M\). Call the other \(r\)-sets bare. Assume every facet contains a unique mark, whose color it inherits, and every bare set lies in one facet of each of the \(d\) colors. These are assumptions on this particular form of sharpness template. The general construction establishes attainment outside this class as well.

**Theorem.** Within this class the following conclusions hold.

1. For odd \(r\), such a template exists exactly when \(d=2\) and there are two disjoint Steiner systems \(S(r-1,r,2r+1)\) on \(E\). Their blocks are precisely the two mark classes. Complementation reverses colors.
2. For even \(r\), \(d\) must be odd. In that case the following conditions are necessary and sufficient. Choose a family \(L\) of \((r-1)\)-subsets, called holes. Every \(r\)-set contains either zero or exactly \(d-2\) holes. Partition the hole-free \(r\)-sets into \(d\) classes. Through each \((r-1)\)-subset outside \(L\) there must be exactly one member of each class. The classes are the mark colors, and complementation preserves colors.
3. In particular for even \(r\) and \(d=3\), the criterion is equivalent to three Steiner systems \(S(r-1,r,2r+2)\) on \(E\cup\{\infty\}\) with identical blocks through \(\infty\) and pairwise disjoint blocks away from \(\infty\). Their common derived system is \(S(r-2,r-1,2r+1)\). Here the convention for \(r=2\) is that a \(0\)-design of index one has one block.

4. **For three markers the template is equivalent, on labeled points, to one Steiner system \(S(r+1,r+2,2r+4)\) on \(E\cup D\), with \(D\) distinguished.** Either object uniquely recovers the other. The affine plane construction corresponds to the small Witt \(S(5,6,12)\).

Each template in the theorem yields a sharp list family by including every undesignated \((r+1)\)-set as an outside list and each marked \(r\)-set together with its color as an old list. The attained ratio is \(d/(r+d)\).

## The disjointness graph and the common lower shadow

Let \(A\) be the adjacency matrix of the Kneser graph \(KG(2r+1,r)\), with adjacency meaning disjointness. Let \(W\) be the incidence matrix of \((r-1)\)-sets versus \(r\)-sets, with containment as incidence. The diagonal entries of \(A^2\) are \(r+1\). Two distinct vertices have one common neighbor if they share \(r-1\) elements, and none otherwise. Therefore
\[
 A^2=I+W^\top W.
\]
Write \(u={\bf1}_M\), and write \(f_c(P)=1\) when the complementary facet of \(P\) has color \(c\), zero otherwise. The assumptions say that the induced subgraph on \(M\) is a perfect matching, and every bare vertex has precisely one neighbor of each facet color. In particular,
\[
 Au=d{\bf1}-(d-1)u.
\]
There are both marked and bare vertices, since each facet has \(r\) further \(r\)-faces. The average of \(u\) is \(d/(r+d)\). For \(x=f_c-f_j\), \(Ax\) vanishes outside \(M\), and on \(M\) its entries permute those of \(x\) by the matching. Thus \(\|Ax\|=\|x\|\) and \(Wx=0\) by the matrix identity. This is precisely the zero lower-shadow trade condition. It gives equal numbers of each color through every \((r-1)\)-set.

For every \((r-1)\)-set \(U\), there is at most one \(r\)-extension of each color. Indeed two distinct extensions of the same color have union of size \(r+1\); its complementary \(r\)-set would have two neighbors of that color. This is impossible for both a bare vertex and a matched vertex. Therefore \(Wu=d{\bf1}_{\overline L}\), where \(L\) is the common uncovered shadow. For a bare \(B\),
\[
 d\,\#\{U\subset B:|U|=r-1,\ U\notin L\}
 =((A^2-I)u)(B)=d(r+2-d).
\]
Thus every bare \(B\) contains exactly \(d-2\) holes. All faces of any mark are covered.

For completeness, write \(g_U(X)={\bf1}_{U\subseteq X}\), and let \(V_i\) be the span of these functions for \(|U|=i\). Summing over one-point extensions shows \(V_0\subseteq\cdots\subseteq V_r\), with \(V_r\) the whole space. If \(|U|=i\),
\[
 Ag_U(X)=(r+1-i){\bf1}_{U\cap X=\varnothing}
 =(r+1-i)\sum_{T\subseteq U}(-1)^{|T|}g_T(X).
\]
Since \(A\) is symmetric, it acts on \(V_i\ominus V_{i-1}\) as multiplication by \(\lambda_i=(-1)^i(r+1-i)\), with the evident \(i=0\) convention. This recovers the classical Kneser spectrum directly. Thus \(Wx=0\) implies \(Ax=(-1)^r x\), since the rows of \(W\) span \(V_{r-1}\). The nonconstant part of \(u\) has eigenvalue \(-(d-1)\), so \(i=r+2-d\) must be odd. In particular \(r-d\) is odd. [Brouwer, Cioabă, Ihringer and McGinnis, Proposition 3.1, crediting Lovász](https://doi.org/10.1016/j.jctb.2018.04.005)

For even \(r\), all the color differences are preserved across the matching, hence both ends of a matched pair have the same color. For odd \(r\), all the differences reverse sign. At a vertex of color \(c\), for each \(j\ne c\) its neighbor must therefore have color \(j\), forcing \(d=2\). The two colors reverse across each pair. Since \(d-2=0\), no bare set contains a hole, and no marked set contains one either. Every \((r-1)\)-set is therefore covered once by each color. This proves necessity in part 1.

## Sufficiency

For odd \(r\) take two disjoint Steiner systems as stated. For either system \(J\), the number of its blocks disjoint from \(X\in\binom Er\) is \(K-{\bf1}_{X\in J}\), by inclusion-exclusion and the constant counts through all sets of sizes less than \(r\). The block density is \(1/(r+2)\), so the average number of disjoint blocks is \((r+1)/(r+2)\). Hence \(K=1\). A bare set has one neighbor in each system. Each mark has exactly one marked neighbor, in the opposite system. Give its complementary facet that opposite color.

For even \(r\), take the holes and partition of part 2 with odd \(d\). They give \(W(f_c-f_j)=0\), hence \(A(f_c-f_j)=f_c-f_j\). As above \(Wu=d{\bf1}_{\overline L}\), so
\[
 A^2u=d(r+2-d){\bf1}+(d-1)^2u.
\]
Averaging gives the density \(d/(r+d)\). The nonconstant component of \(u\) lies in the unique eigenspace with \(|\lambda|=d-1\), where \(\lambda=-(d-1)\) since \(r+2-d\) is odd. Thus \(Au=d{\bf1}-(d-1)u\). Combining this with the color differences gives \(Af_c={\bf1}-u+f_c\) for every \(c\). Each bare vertex therefore sees all colors once, and each mark sees one mark of its own color and none of any other color. This proves the incidence assertions.

In both cases every \((r-1)\)-set is contained in a bare \(r\)-set, since it is in at most \(d\le r+1\) marks and has \(r+2\) distinct \(r\)-extensions. Taking complements shows every \((r+2)\)-set contains an undesignated \((r+1)\)-subset. Each mark lies in a facet by its matched neighbor. Thus the usual minimal hitting-set classification applies: the old minimal sets are the complements of the bare sets and the complements of the facets extended by the unique mark's color. Only the latter remain after adjunction. They all have size \(r+1\). Their number divided by the total is \(|M|/\binom{2r+1}r=d/(r+d)\).

## Three colors and extension of a common derived design

For \(d=3\), no two holes share an \((r-2)\)-set, since their union would be an \(r\)-set with at least two holes. The number of bare \(r\)-sets is \(r\binom{2r+1}r/(r+3)\). Each contains one hole and each hole lies in \(r+2\) bare sets. Therefore
\[
 |L|=\frac{r}{(r+3)(r+2)}\binom{2r+1}r
 =\frac{1}{r-1}\binom{2r+1}{r-2}.
\]
It follows that each \((r-2)\)-set lies in exactly one hole. For each of the three colors, add the blocks \(U\cup\{\infty\}\) for \(U\in L\) to its marked blocks. Every \((r-1)\)-set avoiding \(\infty\) now has one extension, by the common lower-shadow condition. Every \((r-1)\)-set containing \(\infty\) has one extension because \(L\) is a Steiner system. This proves forward implication in part 3.

Conversely, from three extensions as in part 3, delete \(\infty\) and the blocks through it. Their residue \(L\) is an \(S(r-2,r-1,2r+1)\), and each remaining color class covers each \((r-1)\)-subset outside \(L\) exactly once. Its blocks are hole-free. The number of hole-containing \(r\)-sets is \((r+2)|L|=r\binom{2r+1}r/(r+3)\). Each remaining class has \((\binom{2r+1}{r-1}-|L|)/r=\binom{2r+1}r/(r+3)\) blocks. The three disjoint classes thus exhaust all hole-free \(r\)-sets. This proves part 2's criterion and the converse.

At \(r=4\), the common residue is the affine plane of order three and the extensions are three \(S(3,4,10)\) systems. At \(r=5\), the two systems are disjoint copies of \(S(4,5,11)\). The algebraic examples and direct enumeration are in [algebraic-general.md](higher-widths.md).


## A single Steiner system with three distinguished points

Let \(r\) be even and \(D=\{a,b,c\}\). From a three-color template form the following \((r+2)\)-subsets of \(E\cup D\):
\[
 D\cup H,\quad E\setminus H\qquad (H\in L),
 \qquad
 P\cup(D\setminus\{j\}),\quad (E\setminus P)\cup\{j\}
 \qquad(P\text{ a mark of color }j).
\]
These blocks occur in complementary pairs. Each \((r+1)\)-set \(X\) lies in a unique block, as follows.

- If \(X\) contains all three markers, its \(r-2\) exterior points lie in a unique hole \(H\).
- If \(X\) contains two markers, let \(j\) be the missing one. Its \((r-1)\)-set of exterior points is either a hole, giving \(D\cup H\), or has one marked extension of color \(j\), giving the unique block with those two markers.
- If \(X\) contains one marker \(j\), write \(B=X\setminus\{j\}\). A bare \(B\) has one disjoint mark of color \(j\). A marked \(B\) of color \(j\) has its own-color matched neighbor as the unique disjoint mark. In each case that neighbor \(P\) gives the unique block \((E\setminus P)\cup\{j\}\). If \(B\) has a different color \(k\), its only marked neighbor has color \(k\), and the unique containing block is \(B\cup(D\setminus\{k\})\).
- If \(X\) contains no markers, let \(B=E\setminus X\). A marked \(B\) gives the single-marker block \(X\cup\{c(B)\}\). A bare \(B\) has one hole \(H\subset B\), giving the unique exterior block \(E\setminus H\).

Conversely, take a Steiner system \(S(r+1,r+2,2r+4)\) on \(E\cup D\). For each \(j\in D\), derive it at the two points of \(D\setminus\{j\}\). The result is a Steiner system \(S(r-1,r,2r+2)\) on \(E\cup\{j\}\). Identify the last point in each derived system with \(\infty\). Their blocks through \(\infty\) coincide, since they all come from blocks containing \(D\). Their exterior blocks are pairwise disjoint: otherwise one \(r\)-set would complete two pairs of markers to blocks sharing \(r+1\) points. Part 3 now gives the complementary template.

The original Steiner system is complement-closed. Here is a short proof. Put \(k=r+2\), which is even. For any \(k\)-set \(Y\) the number of blocks disjoint from \(Y\) equals \(K+{\bf1}_{Y\text{ is a block}}\) by inclusion-exclusion and the design equations through sets of size less than \(k\). The only possible disjoint \(k\)-set is the complement of \(Y\), so the average of this number is exactly the block density. This forces \(K=0\). Thus the blocks with two or three markers determine their complementary blocks, and the two constructions are inverse. Complement closure and the extension of a derived system by one point are classical design results of Mendelsohn. The statement here identifies precisely the sharp adjunction templates that encode these systems with a distinguished triple. [Mendelsohn, *A Theorem on Steiner Systems*, §4, 1970](https://doi.org/10.4153/CJM-1970-117-0)


The correspondence between one perfect code in an odd graph and a Steiner system is classical. In the odd-rank conclusion here the sharpness incidences force *two disjoint* systems with specified roles. The three-marker conclusion reconstructs a design on the union of the exterior and marker points. [Hammond and Smith, *Perfect codes in the graphs Oₖ* (1975)](https://www.sciencedirect.com/science/article/pii/0095895675900878) · [Independent reconstruction proof](witt-converse-review.md)

## Self-blocking extremizers on \(2s-1\) exterior points

**Corollary.** Let \(s=r+1,\ 2\le d\le s\). Suppose the old \(s\)-uniform list family \(A\) is its own blocker, uses \(2s-1=2r+1\) distinct exterior points \(E\), and attains \(d/(r+d)\). Then its sharpness template is necessarily of the complementary form above and \(r\) is even. Conversely, every even-\(r\) template in the theorem gives a self-blocking sharp family. For \((s,d)=(5,3)\), on nine exterior points, there is exactly one self-blocking sharp instance up to relabeling.

Write \(A_0\) for the exterior members of \(A\). By equality in the exchange criterion, every old minimal hitting set meeting \(D\) meets it at just one marker. Since \(A=b(A)\), all remaining old lists are \(P\cup\{c(P)\}\) with \(|P|=r\). A petal cannot have two colors: deleting \(c\) from an old minimal hitting set of the form \(C\cup\{c\}\) leaves a core missing exactly one old list, and a core missing \(P\cup\{c\}\) would also miss \(P\cup\{c'\}\). Such a core exists for each marked list, since every list in the blocker of a clutter has a transversal intersecting it in any prescribed one of its points. Explicitly, take the color \(c\) and all vertices outside the list, which hits the other lists by uniformity; minimize while retaining \(c\), the only point available for the list. Write \(M\) for the petals.

For each \(r\)-subset \(B\subseteq E\) the set \(E\setminus B\) has size \(s\). It hits all pure old lists, since none can be contained in \(B\). It hits all colored old lists exactly when \(B\notin M\). In this case it contains an old minimal hitting set, and every such set has size \(s\) by self-blocking. Thus \(E\setminus B\) is itself an old minimal hitting set. Conversely every pure list is a hitting set. This gives
\[
 A_0=\{E\setminus B:B\in\tbinom Er\setminus M\}.
\]
Consequently the allowed exterior \(s\)-sets are precisely \(F=E\setminus P\) for \(P\in M\). Since \(P\cup\{c(P)\}\) is itself minimal, deleting its color gives a core \(P\) that misses a unique old list. This missed list contains \(c(P)\), and its petal is the unique mark in \(F\). Thus every complementary facet has the color of its complement. At each bare \(B\), the exchange from the avoiding old minimal set \(E\setminus B\) with each color gives exactly one same-color facet through \(B\). Indeed, replacing the pivot \(x\) by \(j\) produces the old list \(((E\setminus B)\setminus\{x\})\cup\{j\}\), whose core complements to \(B\cup\{x\}\). The matching-color reversal proved above excludes odd \(r\). For even \(r\) the complementary template gives the pure old blockers \(E\setminus B\) and the colored old blockers \(P\cup\{c(P)\}\), exactly the original list family.

At \(r=4,d=3\), the three-marker bijection now applies without assuming complementary form. The small Witt \(S(5,6,12)\) is unique up to isomorphism. Its automorphism group \(M_{12}\) is sharply five-transitive, hence transitive on ordered marker triples. This proves uniqueness of the self-blocking sharp instance up to exterior relabeling even when the three marker names must be fixed in order. With \(E\) and \(D\) fixed as labeled sets, the bijection gives \(12!/95040=5040\) labeled instances. The stabilizers of the marker triple have orders \(432\) setwise and \(72\) pointwise. [Cameron, *From \(M_{12}\) to \(M_{24}\)*, p. 5](https://cameroncounts.wordpress.com/wp-content/uploads/2015/01/m12.pdf#page=5)
