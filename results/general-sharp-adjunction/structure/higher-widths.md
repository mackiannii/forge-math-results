# Finite algebraic sharpness witnesses in widths five and six

## The affine plane gives the sharp ratio 3/7 at width five

Take the points of the affine plane \(E=\mathbb F_3^2\) as nine outside labels. The four parallel classes of lines are called directions. Take as the three additional colors \(D\) the three partitions of the four directions into two unordered pairs.

An *arc* is a four-point subset containing no line. Each arc has the form
\[
 P=\{z+u,z-u,z+v,z-v\}
\]
for a unique center \(z\) and a unique pair of distinct directions \(\{\langle u\rangle,\langle v\rangle\}\). There are \(9\binom42=54\) sets of the displayed form. Each is an arc, as an affine change of coordinates reduces it to \(\{\pm e_1,\pm e_2\}\), whose six pairs do not have their third collinear point in the set. The center is the sum of its four points in characteristic three, and the directions then follow. Finally, among the \(\binom94=126\) four-sets, exactly \(12\cdot 6=72\) contain a line. No four-set contains two distinct lines. This proves exhaustion.

Mark every arc. Color it by the partition containing its pair of directions and the complementary pair. Take all sets \(E\setminus P\) for arcs \(P\) as the five-point facets. For fixed center \(z\), there are four antipodal pairs about \(z\). Thus the complement of an arc consists of \(z\) and the two other antipodal pairs. It contains precisely one arc, formed by those two pairs, of the same color as \(P\). Indeed, a four-subset of the complement containing \(z\) also contains an antipodal pair and hence a line.

A bare four-set \(B\) consists of a full line \(L\) and one point off \(L\). Its complement consists of two points on a line \(L_1\) parallel to \(L\), and all three points on the remaining parallel line \(L_2\). The arcs in this complement consist of the two points on \(L_1\) and two on \(L_2\). Each such set is an arc, since a line with a different direction meets those two rows in at most two points. Let \(m\) be the omitted point on \(L_1\), and \(m'\) the omitted point on \(L_2\). Put \(z=(m+m')/2\), \(v=(m'-m)/2\), and take \(u\ne0\) parallel to \(L\). The four arc points are \(z\pm u\pm v\). The antipodal directions are \(\langle u+v\rangle,\langle u-v\rangle\). They are the two directions complementary to \(\langle u\rangle,\langle v\rangle\). As \(m'\) varies, \(\langle v\rangle\) takes all three directions transverse to \(L\). The three arcs have distinct colors. Taking complements proves that exactly one facet of each color contains \(B\).

No six-set has all its five-subsets designated. Write its complement as a triple \(U\). Extend \(U\) to a four-set containing a line, by taking any fourth point if \(U\) is a line and by completing a pair of its points to a line otherwise. Its complement is an undesignated five-subset of the original six-set. The same argument shows that each triple is contained in a bare four-set.

**Old lists and weights.** Include every five-subset of \(E\) except the 54 facets. Also include \(P\cup\{c(P)\}\) for each of the 54 arcs. This gives 126 old lists of size five. An old hitting set omitting the outside subset \(Z\) must have no outside list in \(Z\), and must retain the color of each marked arc in \(Z\). The preceding six-set condition implies that \(|Z|\le 5\). For \(|Z|=5\), the omission is a facet with exactly one arc, so its unique minimal hitting set is \((E\setminus Z)\cup\{c(Z)\}\). For a bare four-set \(Z\), the complement \(E\setminus Z\) is minimal, since every extension is forbidden or contains a mark. A marked four-set extends to a facet of the same color. Every smaller omission extends to a bare four-set. This exhausts the old blockers. Adjoining \(D\) retains precisely the facet blockers, since through each bare four-set there is a facet of every color. All old and new minimal hitting sets have size five. The exact weights are \(126/5^5\) and \(54/5^5\). Thus the ratio is \(3/7\), below \(1-e^{-3/5}\) since \(e^{3/5}>1+3/5+(3/5)^2/2>7/4\). It attains the lower bound of Allagan et al. at this parameter pair. [Original Lemma 7.9 and Conjecture 8.3](https://arxiv.org/html/2612.00371v1)

## Two modular witnesses over eleven points

Let \(E=\mathbb F_{11}\). Take the group of 55 maps \(x\mapsto ax+b\), where \(b\in E\) and \(a\in\{1,3,4,5,9\}\). In the table, take the orbit of each displayed seed. A row specifies the marked sets and facets of one color. Within each parameter pair take as bare sets all unmarked \((s-1)\)-subsets. Use all outside \(s\)-sets except facets as old lists, together with the marked sets extended by their colors.

| Width | Color | Mark seeds | Facet seeds |
|---|---:|---|---|
| 5 | 0 | 0126 | 01239 |
| 5 | 1 | 0124 | 01235 |
| 6 | 0 | 01247, 01239 | 012457, 012349 |
| 6 | 1 | 01235, 01269 | 012346, 012689 |

Each string lists its points as individual base-ten digits. The certificates below check the orbit arithmetic and the minimal hitting sets by enumeration. At width five there are 110 marks, 220 bare four-sets and 110 facets, giving 462 old lists. The old and new minimal hitting sets number 330 and 110, all of size seven, for a ratio \(1/3\).

At width six there are 132 marks, 330 bare five-sets and 132 facets. All 462 old lists have size six. The old and new blockers have 462 and 132 members, respectively, all of size six, giving \(2/7\). The independent standard-library program [algebraic_witness_check.py](checks/algebraic_witness_check.py) enumerates all \(2^{n+d}\) hitting-set candidates from the original lists for each of the three examples. It also checks every local incidence and the equality of the full old and new blockers with the predicted sets.

**Design interpretation of width six.** The marks of each color form a Steiner system \(S(4,5,11)\). The two systems are disjoint. The six-point facets are their complements, with color reversed. More generally, suppose \(r\ge3\) is odd and two disjoint \(S(r-1,r,2r+1)\) systems exist on the same point set \(E\). Their blocks as marks, in distinct colors, and their complements as facets with reversed colors give sharpness at width \(s=r+1,d=2\).

Indeed, let \(J\) be either system. For every \(r\)-subset \(X\) the number \(a(X)\) of members of \(J\) disjoint from \(X\) is \(1-{\bf1}_{X\in J}\). Inclusion-exclusion over points of \(X\) gives \(a(X)=K+(-1)^r{\bf1}_{X\in J}\), where \(K\) is constant because every \(i\)-set for \(i<r\) lies in a fixed number of blocks. Every \(r\)-set is in \(J\) with frequency \(1/(r+2)\), by counting \((r-1)\)-faces. The average of \(a(X)\) is \((r+1)/(r+2)\), since the complement of \(X\) contains \(r+1\) potential blocks. Therefore \(K=1\).

It follows that each facet contains exactly one mark, of its assigned color, and every bare \(r\)-set is in exactly one facet of each color. Each marked set extends to a facet by its unique disjoint block of the other system. Every \((r-1)\)-set is contained in exactly two marked \(r\)-extensions, out of \(r+2\) possible extensions, so extends to a bare \(r\)-set. By taking complements, this also proves that any \((r+2)\)-set has an undesignated \((r+1)\)-subset. Thus the same blocker argument applies. The explicit two systems at \(r=5\) give the width-six witness. The assumption of two disjoint systems is substantive; this conditional construction alone does not give unbounded widths.

**Geometric attribution.** The 54 four-arcs of the affine plane of order three and their three classes of size 18 occur in the classical construction of the Witt designs. Their use as colored old lists, together with the complementary facets and blocker count, gives the sharp adjunction result above. [Cuypers, §9.2, *The Mathieu groups and their geometries*](https://hansc.win.tue.nl/mathieu.pdf#page=13)
