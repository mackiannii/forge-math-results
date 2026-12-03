# Recovering and counting the geometric extremizers

Fix `d=2,3,4`, `m≥2`, `Q=17^m`, `N=Q+1` and `b=binom(N,3)/816`. On every one of the `b` projective sublines choose an arbitrary relabeling of the explicit eighteen-point template and its `d` markers. The marker set is common to the whole construction. Write `a(m,d)` for the number of unlabelled old list families that result. The following asymptotic counts exactly this construction class.

\[
 a(m,d)=\frac{L_d^{\,b}}{mQ(Q^2-1)d!}\bigl(1+O(e^{-c_dN^2})\bigr),\qquad L_d=18!d!/2.
\]

With probability tending to one, independent uniform choices on the sublines give a hypergraph with trivial automorphism group. These assertions complement the exact exchange criterion for arbitrary extremizers. The count here ranges over the full orbit of the fixed local template, without imposing a common orientation or choice of local coordinates.

## Isomorphisms

The old lists intrinsically determine the markers, the circles, each circle's two halves up to interchange, and its marked triples, facets and their colors. The first three assertions follow from the 2-section and the connected components of the facet-overlap graph in [the reconstruction proof](geometry.md). For the last, each marked triple carries its unique marker, and each facet contains exactly one marked triple. Lists lying across circles are also determined: an exterior four-set is an old list exactly when it is not a designated facet. Thus two assignments are isomorphic exactly when a single permutation of markers and a circle-design automorphism carry their local decorations to one another on every circle. In particular the full group of points and marker labels acts on the set of allowable local assignments as prescribed here. Projection to decorations is injective on the labelled assignments, since the template can be read back on each circle from the old lists.

On one circle the template's only nonidentity automorphism interchanges its halves. One finite verification enumerates the permutations of a nine-point half preserving triple colors up to a common marker permutation, and checks the chosen opposite rows for pairs of such permutations. A second calculation constructs the bipartite graph of **all old lists and points**, putting no partition on points, and computes its automorphism group with nauty/Traces. The graph has respectively 2,796, 2,580 and 2,364 vertices representing old lists. The group has order two in all three cases. Distinct lists have distinct neighborhoods, so its vertex-part-preserving graph group equals the hypergraph group. The visible half swap realizes order two. Consequently the number of labelled local states is `L_d` by orbit–stabilizer. For reproduction see [permutation enumeration](checks/local-template-symmetry.py) and [independent incidence computation](checks/nauty-adjunction.py). The graph automorphism algorithms are due to [McKay and Piperno](https://arxiv.org/abs/1301.1493).

## The ambient group

For `m≥2` the automorphism group of the undecorated circle design is `PΓL₂(Q)`, of order `m Q(Q²−1)`. We recall a proof to specify exactly which ambient permutations enter the count. The classical spherical designs are described by [Huber, Main Theorem (2)](https://arxiv.org/html/math/0401350v1).

After composing a circle automorphism with a projectivity, assume it fixes `∞,0,1`. Its finite part `f` maps affine lines over `F₁₇` to affine lines, since these with `∞` adjoined are exactly the circles through `∞`. The fundamental theorem of affine geometry in dimension `m≥2` makes `f` additive. Equivalently, a bijection preserving lines preserves affine planes and parallel lines, hence the parallelogram formula for independent vectors. For dependent nonzero `u,v`, use a vector off their line to compare `f((u+v)+w)` and `f(u+(v+w))`; the case `u+v=0` follows by the same off-line comparison. The composite `g(x)=1/f(1/x)` is additive for the same reason, with `g(0)=0`.

For nonzero `a,b` with `ab≠1` use the field identity

\[
 a-(a^{-1}+(b^{-1}-a)^{-1})^{-1}=a^2b.
\]

Apply `f` using additivity and the reciprocal relation between `f` and `g`. The result is `f(a²b)=f(a)²g(b)`, also true directly for `ab=1` and for zero arguments. Putting `a=1` gives `g=f`. Putting `b=1` then gives preservation of squaring. Polarizing squares in characteristic 17 gives preservation of multiplication. Thus `f` is a field automorphism. Conversely every projective semilinear map carries circles to circles. At `m=1` there is only one circle, so its undecorated group is the full symmetric group on eighteen points. The algebraic identity is classical; see [Mattarei on Hua's identity](https://arxiv.org/abs/math/0511538).

## Almost every decoration is rigid

Let the point permutation `γ` be a nonidentity circle automorphism. Choose `x` with `γx≠x`. There are `λ₁=binom(N−1,2)/binom(17,2)` circles through `x` and `λ₂=(N−2)/16` containing both `x` and `γx`, by unique triple ownership. Every circle containing `x` but not `γx` is moved by `γ`. Hence it moves at least `M=λ₁−λ₂` circles, of order `N²`.

Fix also a marker permutation `ρ`. On an orbit of `ℓ` circles under `γ`, compatibility of the decorations with `(γ,ρ)` determines all states from the first. Thus its probability under independent uniform decoration is at most `L_d^(1−ℓ)`. The moved circles contribute at most `L_d^(−M/2)`. If `γ` is the identity but `ρ` is nontrivial, no decoration is fixed, since every marker occurs on a local list. Summing over the other group elements bounds the probability of any nontrivial automorphism by `exp(−Ω(N²))`. Burnside's lemma gives the displayed formula, since the ratio of the total nonidentity contributions to the identity contribution obeys this same upper bound. Even the simpler subfamily in which only the marker names are independently permuted has `exp(Θ(N³))` isomorphism classes and is asymptotically rigid by the same calculation with `d!` independent states.

**Scope.** The circle design and its semilinear group are classical. The recovery from the old weighted-adjunction instance and enumeration of these extremizers are applications to the present problem. Rigidity concerns automorphisms of a decorated hypergraph. Each such hypergraph still has its intrinsic decomposition into its circles.
