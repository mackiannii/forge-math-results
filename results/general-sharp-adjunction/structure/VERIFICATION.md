# Verification of the structural results

The independent mathematical checks cover the circle construction, recovery, orbit count, growth bound, the design correspondence and its converse. These are written proofs. The [kernel audit](../VERIFICATION.md) applies to the all-parameter attainment theorem, its blocker formula and the best-constant result with their stated external premises.

| Computation | Measured result |
| --- | --- |
| Local symmetry, by permutations of the halves and separately by nauty/Traces on the original list incidence graph | Group order 2 at each of the three parameters |
| Facet overlaps for the 18-point template | Two components per circle. Each uses all 18 points. At marker counts 2, 3 and 4 each component has 216, 324 and 432 facets, respectively. |
| Independent blocker census for (5,3) on nine exterior points | 126 before, 54 after. All have size five. Ratio 3/7. |
| Reconstructed small Witt design | 132 distinct six-point blocks, each of the 792 five-subsets covered once. The reconstructed blocks recover all 54 colored marks. |
| Eleven exterior points at (5,2) and (6,2) | Blocker counts 330 to 110 and 462 to 132. Ratios 1/3 and 2/7. |
| Exclusion at (5,3) on eight exterior points | All three RUP refutations replayed. They have 205, 296 and 161 additions. |
| Exclusion at (4,4) on nine exterior points | All fifteen refutations replayed. A second implementation checked 164,834 additions. All fifteen end with the empty clause. |

The finite exclusions use a mathematical reduction from arbitrary old lists to finite incidence constraints. The certificate checkers establish unsatisfiability of the resulting formulas. The [nine-point audit](order-nine-review.md) gives the independent case count, reduction review and second replay. Reproduction instructions are in [order-nine.md](order-nine.md) and [palette-gap.md](palette-gap.md).

The SHA-256 digests of the eight- and nine-point bundles are respectively `30ce70d0cc20bf0884fef9018cab2c9680d14a9d10685bf2a439e1b531c441ca` and `ac05a44cb0ba467af1c48f5e99d82da238e40c155277975601901261b753c8fa`. The unbounded-degree claims use the proofs. The finite computations verify their templates. The latest novelty search is dated 3 December 2026. Human peer review remains open.
