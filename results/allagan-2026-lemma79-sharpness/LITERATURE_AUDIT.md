# Literature & Novelty Audit: Exact `3/5` Sharpness of Allagan et al. Lemma 7.9 at `s = d = 3`

**Audit Date:** 2026-12-03  
**Target Claim Audited:** Exact sharpness (`3/5`) of Lemma 7.9 of Allagan, Bobga, Pereyra, Ngwane, and Gao (`arXiv:2612.00371v1`) at $s = d = 3$ via the self-dual $10$-list $1$-factorization family $\mathcal{A}_{10}$, together with the $d \le 2$ proof and Steiner-system obstruction at $s \in \{4, 5\}$.

---

## 1. Clear Separation of Prior Art vs. Candidate New Contribution

- **Established Prior Art (Explicitly Credited — NOT Claimed as Novel):**
  1. **Allagan, Bobga, Pereyra, Ngwane, and Gao (2026)**, *"Beyond the First Two Choice-Number Thresholds of Complete Bipartite Graphs"*, `arXiv:2612.00371v1` (submitted 2026-11-30). Defines $W_s(\mathcal{A})$, proves Lemma 7.9 ($W_s(\mathcal{A}^+) \ge \frac{t}{1+t-1/s} W_s(\mathcal{A})$), proves Proposition 7.10 (limiting sharpness of $1 - e^{-t}$ for pairwise disjoint base lists), and poses Conjecture 8.3 (Sharp adjunction).
  2. **The Omega Institute (`trureturing`, Issue #38223 & PR #38249, merged 2026-12-03)**, [`allagan-et-al-2026-sharp-adjunction.html`](https://the-omega-institute.github.io/trureturing-mdbook/Problems/allagan-et-al-2026-sharp-adjunction.html). **First refuted Conjecture 8.3** at $s = d = 3$ using an $8$-list $3$-uniform family $\mathcal{A}_8$ on $7$ colors attaining $W_3(\mathcal{A}_8) = 32/81$, $W_3(\mathcal{A}_8^+) = 20/81$, and ratio $5/8 = 0.625 < 1 - e^{-1}$. Their report explicitly notes: *"The example has ratio strictly above the lower factor $3/5$ from Lemma 7.9, and the old lists overlap. The optimal factor for overlapping families and the proposed downstream bounds remain unverified here."*
- **Candidate New Contribution Audited Below:**
  - The $10$-list self-dual $1$-factorization construction $\mathcal{A}_{10}$ closing the gap between $3/5$ and $5/8$ with **exact equality** $W_3(\mathcal{A}_{10}^+)/W_3(\mathcal{A}_{10}) = 3/5$, proving Lemma 7.9 is tight at $s = d = 3$.
  - Identification of the nested chain $\mathcal{A}_8\,(5/8) \subset \mathcal{A}_9\,(19/31) \subset \mathcal{A}_{10}\,(3/5)$, the elementary proof that Lemma 7.9 already beats $1 - e^{-d/s}$ for all $d \le 2$, and the Steiner-system obstruction $S(s-2, s-1, 2s-2)$ for uniform self-dual equality at $s \in \{4, 5\}$.

---

## 2. Multi-Venue Search Methodology & Measured Results (2026-12-03)

| Venue / Source | Exact Queries / Targets Inspected | Measured Result |
| --- | --- | --- |
| **arXiv (`2612.00371` full text & revision history)** | Inspected `https://arxiv.org/abs/2612.00371` and full HTML of `2612.00371v1` for `"3/5"`, `"10/27"`, `"factorization"`, `"K_4"`, `"tight"`, and `"sharp"` around Lemma 7.9 / Conjecture 8.3. | Only **`[v1]` (Mon, 30 Nov 2026 21:07:19 UTC)** exists; no `v2` revision. Zero occurrences of `3/5`, `10/27`, `1-factorization`, or any sharpness claim for Lemma 7.9. |
| **Authors' companion artifacts (OpenAlex / Zenodo / *Axioms*)** | Checked `doi:10.5281/zenodo.24640258` (2026-11-29 supplementary software for `2612.00371`) and `doi:10.3390/axioms15040252` (2026-03-27, *"Sharp Choice Number Thresholds for Complete Bipartite Graphs"*). | `axioms15040252` addresses $k=0, 1$ Hoffman–Johnson thresholds (`n_0`) and does not contain Lemma 7.9 or the $W_s$ adjunction ratio. `zenodo.24640258` contains incidence-enumeration certificates for $t_2(4), t_2(5)$; full archive contents were not downloaded/inspected line-by-line (noted in Section 3). |
| **GitHub (`the-omega-institute/trureturing` & global issue/PR search)** | Queried GitHub API `search/issues?q=2612.00371+OR+"sharp+adjunction"` and `repo:the-omega-institute/trureturing+allagan`; read full rendered `trureturing-mdbook` page for `allagan-et-al-2026-sharp-adjunction`. | Only PR #38249 (`5/8` refutation) and Issue #38223 (preregistration) match `2612.00371`. No `3/5` construction or Lemma 7.9 sharpness proof found. |
| **Public problem trackers (`isitsolved.com`)** | Checked `https://isitsolved.com/?q=2612.00371` and web search for `"2612.00371" "3/5" OR "10/27" OR "Lemma 7.9"`. | No record of `3/5` or `10/27` sharpness construction. |
| **Google Scholar / Web search** | Searched `"allagan" "2612.00371" OR "sharp adjunction" "hitting set" "3/5" OR "10/27" OR "Lemma 7.9"` and `"Beyond the First Two Choice-Number Thresholds of Complete Bipartite Graphs" "3/5" OR "sharp"`. | Returned `arXiv:2612.00371`, `axioms15040252`, and Omega's `trureturing` repo; zero hits for a `3/5` sharpness construction. |
| **zbMATH Open API** | Queried `api.zbmath.org/v1/document/_search` for `"Allagan choice-number"` (5 older hits, 2008–2015) and `"minimal hitting sets adjunction weight"` (`0` hits / HTTP 404 empty set). | No prior sharpness construction for $W_s(\mathcal{A}^+)/W_s(\mathcal{A})$. |
| **MathSciNet (via web search)** | Searched `site:mathscinet.ams.org "Allagan" "choice-number"` and `"hitting set" "weight" "adjunction"`. | Only earlier choice-number papers by J. A. D. Allagan; `2612.00371` (posted 2026-11-30) is too recent for MathSciNet indexing. |
| **MathOverflow (StackExchange API v2.3)** | Queried `api.stackexchange.com/2.3/search/advanced?site=mathoverflow` for `"hitting set weight adjunction"`, `"choice-number complete bipartite hitting set"`, and `"Allagan"`. | `0` hits across all three queries. |
| **OpenAlex & Crossref** | Searched `"Beyond the First Two Choice-Number Thresholds of Complete Bipartite Graphs"` and `"minimal hitting sets adjunction weight list coloring"`. | `arXiv:2612.00371` has `cited_by_count = 0`; no citing papers or independent sharpness constructions indexed. |

---

## 3. Remaining Uncertainty & Limitations

1. **Preprint recency (`arXiv:2612.00371v1`, posted 2026-11-30):** Because the source preprint is only three days old as of this audit, concurrent unpublished notes, private correspondence with the authors, or unindexed forum threads (e.g., Zulip / Discord / private Lean repos) cannot be ruled out by automated bibliographic search.
2. **Classic hypergraph / transversal terminology:** The weight functional $\sum_{T \in \mathcal{H}(\mathcal{A})} s^{-|T|}$ is related to Kraft/LYM-type transversal sums and self-dual $3$-uniform intersecting hypergraphs (the $10$-edge self-dual family $\mathcal{A}_{10}$ on $7$ vertices is a classical self-dual intersecting $3$-graph / $1$-factorization of $K_4$ extended by $\binom{E}{3}$, related to the Fano-plane / $K_4$-factorization family). While the underlying self-dual $3$-graph itself is elementary and may appear in classical Sperner/hypergraph literature under different terminology, we found no prior record connecting it to the adjunction ratio $W_s(\mathcal{A}^+)/W_s(\mathcal{A})$ or Lemma 7.9 of Allagan et al.
3. **Paywalled / uninspected archives:** MathSciNet full-text search requires institutional subscription (only public web indexing was queried), and the raw tarball of Zenodo `10.5281/zenodo.24640258` was not inspected file-by-file.
4. **Action:** Independent confirmation from the original authors (staged in `submissions/allagan_author_correspondence.md`, awaiting approval) is the appropriate next step before any journal/arXiv submission.
