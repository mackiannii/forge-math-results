# Random marker permutations on subfield circles

Fix d∈{2,3,4}, N=17ᵐ+1 and the K=C(N,3)/C(18,3) circles. Fix an identification from each circle to the exact eighteen-point template. On each circle independently choose a uniform permutation of the d marker colors, leaving the marked triples and exterior facets otherwise fixed. Write A for the resulting old list family. Then

    Pr(Aut(A) ≠ 1) ≤ N! d! (d!)^{−(λ₁−λ₂)/2} = exp(−Ω(N²)),
    λ₁=C(N−1,2)/C(17,2),    λ₂=(N−2)/16,

where the exponential estimate is for N→∞ and the first upper bound may exceed 1 at the smallest order. In this fixed-label construction the logarithm of the number of asymmetric isomorphism classes is K log(d!) + O(N log N).

The undecorated old 2-section identifies D as precisely the nonuniversal vertices. The missing exterior quadruples recover the circles through the triple-overlap components, independently of their colors, by `geometric-products.md` and `checks/facet_components.py`. An automorphism must be some pair (γ,ρ) of an exterior circle automorphism and a marker permutation. Every marker occurs on some triple, and each marked triple has just one marker. Thus γ=identity forces ρ=identity. On one circle every one of the d! states yields different colored data, since each marker occurs there.

For fixed (γ,ρ), the state on a source circle determines at most one compatible state on its successor. If the transported raw template is incompatible, it determines none. Independence across circles then bounds the probability on an orbit of length ℓ by (d!)^{−(ℓ−1)}. For M moved circles the nontrivial orbit lengths give a product at most (d!)^{−M/2}. The λ expressions follow by counting the triples through one or two points, respectively, in a Steiner 3-(N,18,1) design. If γ moves x to x′, any circle containing x and missing x′ must move. There are exactly λ₁−λ₂ of these. Union bounding over at most N! d! pairs proves the probability estimate. Since log(N! d!)=O(N log N) and λ₁−λ₂=Θ(N²), the decay follows for fixed d.

The total (d!)ᴷ assignments yield that many distinct labeled hypergraphs, because each marked exterior triple is in one circle and each local state is visible. At least (1−exp(−Ω(N²)))(d!)ᴷ of them are asymmetric. Any one isomorphism class accounts for at most N! d! assignments, since the marker set is intrinsically determined. Dividing by that bound gives the lower estimate. The number of all assignments gives the upper estimate. All these systems have the same recovered circle design and the same exact adjunction ratio. The count concerns these random local marker permutations with fixed point identifications. It makes no claim to enumerate all extremizers.
