# Verification Report: Erdős #600(ii) Induced-Matching, Multi-Apex, Vertex Sampling, and Two-Edge Replacement Framework

**Verification Date:** 2026-12-03  
**Pinned Lean Toolchain:** `leanprover/lean4:v4.28.0`  
**Pinned Mathlib Commit:** `leanprover-community/mathlib4` `v4.28.0` (`8f9d9cff6bd728b17a24e163c9402775d9e6a365`)

## Unconditional Status

Zero external mathematical premises, zero custom Lean axioms, and zero unformalized hypotheses are used. All sixteen theorems — `Erdos600InducedMatching.e_eq_sInf_erdos600Prop`, `Erdos600InducedMatching.density_tendsto_zero`, `Erdos600InducedMatching.canonical_matching_is_induced_and_disjoint`, `Erdos600InducedMatching.induced_matching_extension_admissible_and_card`, `Erdos600InducedMatching.F3_ge_of_induced_matchings`, `Erdos600InducedMatching.exists_infinitely_many_tail_record_orders`, `Erdos600InducedMatching.induced_matching_disproves_part_ii`, `Erdos600InducedMatching.induced_matching_proportional_disproof`, `Erdos600InducedMatching.part_ii_implies_canonical_degree_bound`, `Erdos600InducedMatching.random_vertex_sampling_bound`, `Erdos600InducedMatching.multi_apex_extension_admissible_and_card`, `Erdos600InducedMatching.telescoping_ratio_identity`, `Erdos600InducedMatching.sublinear_cover_disproves_part_ii_r2`, `Erdos600InducedMatching.generalized_fixed_r_multi_apex_disproof`, `Erdos600InducedMatching.two_edge_triangle_replacement_bound`, and `Erdos600InducedMatching.extremizer_multi_covered_triangles_bound` — are proved **100% unconditionally** from stock Mathlib `v4.28.0`.

## Measured Verification Outputs

1. **Lake Build (`bash verify.sh` step 1/4, exit code `0`):**
   - Result: `Build completed successfully (2030 jobs).` (`Challenge`, `Defs`, `Asymptotics`, `InducedMatching`, `DisproofCriterion`, `MultiApex`, and `Solution`; zero warnings in all 6 proof modules under `warningAsError = true` and `autoImplicit = false`; only the 16 expected `sorry` warnings on lines 137, 141, 146, 157, 173, 182, 186, 198, 211, 221, 226, 242, 247, 258, 269, and 278 of `Challenge.lean`).
   - Every `.lean` file uses Lean's `module` header and `Challenge.lean` is `287` lines (`< 1000`).
2. **Cross-Environment `Challenge` vs. `Solution` Comparator & Transitive Axiom Audit (step 2/4, exit code `0`):**
```text
OK: Erdos600InducedMatching.e_eq_sInf_erdos600Prop | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Erdos600InducedMatching.density_tendsto_zero | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Erdos600InducedMatching.canonical_matching_is_induced_and_disjoint | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Erdos600InducedMatching.induced_matching_extension_admissible_and_card | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Erdos600InducedMatching.F3_ge_of_induced_matchings | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Erdos600InducedMatching.exists_infinitely_many_tail_record_orders | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Erdos600InducedMatching.induced_matching_disproves_part_ii | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Erdos600InducedMatching.induced_matching_proportional_disproof | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Erdos600InducedMatching.part_ii_implies_canonical_degree_bound | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Erdos600InducedMatching.random_vertex_sampling_bound | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Erdos600InducedMatching.multi_apex_extension_admissible_and_card | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Erdos600InducedMatching.telescoping_ratio_identity | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Erdos600InducedMatching.sublinear_cover_disproves_part_ii_r2 | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Erdos600InducedMatching.generalized_fixed_r_multi_apex_disproof | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Erdos600InducedMatching.two_edge_triangle_replacement_bound | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Erdos600InducedMatching.extremizer_multi_covered_triangles_bound | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
COMPARATOR_AUDIT_PASS: 16 theorem(s) verified between Challenge and Solution.
```
3. **Direct `#print axioms` Check on `Solution` (step 3/4, exit code `0`):**
```text
'Erdos600InducedMatching.e_eq_sInf_erdos600Prop' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos600InducedMatching.density_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos600InducedMatching.canonical_matching_is_induced_and_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos600InducedMatching.induced_matching_extension_admissible_and_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos600InducedMatching.F3_ge_of_induced_matchings' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos600InducedMatching.exists_infinitely_many_tail_record_orders' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos600InducedMatching.induced_matching_disproves_part_ii' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos600InducedMatching.induced_matching_proportional_disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos600InducedMatching.part_ii_implies_canonical_degree_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos600InducedMatching.random_vertex_sampling_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos600InducedMatching.multi_apex_extension_admissible_and_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos600InducedMatching.telescoping_ratio_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos600InducedMatching.sublinear_cover_disproves_part_ii_r2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos600InducedMatching.generalized_fixed_r_multi_apex_disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos600InducedMatching.two_edge_triangle_replacement_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos600InducedMatching.extremizer_multi_covered_triangles_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
```
4. **Fresh Independent Kernel Replay (`lean4checker --fresh Solution`, step 4/4, exit code `0`):**
```text
Searching for modules matching: [Solution]
Found 1 modules to check
VERIFY_PASS: erdos-600-induced-matching
```
5. **Privacy, Hygiene, Palomar `module` & `formalization.yaml` (`v0.4`) Schema Audit (`scripts/privacy_audit.py`):**
   - `0` forbidden tokens (`sorry`, `admit`, custom `axiom`, `native_decide`, `implemented_by`, private paths, or internal references in any proof module).
   - Validated against `mathlib-initiative/formalization.yaml` `v0.4` JSON Schema.

## Pinned File Checksums (SHA-256)

| File | SHA-256 | Lines |
| --- | --- | :---: |
| `Challenge.lean` | `2a28a11934f4fc98a43f3db9b513c24daa77ec62dc48d26e823ce51140a53eeb` | 287 |
| `Defs.lean` | `a8fa4463cd5ae2d8959697267380e49be2baa77df94f406003783eb775745a69` | 330 |
| `Asymptotics.lean` | `3ae3cbce120b034216025b5f0ed29af82ad30bd12fd9570241f738b11f0d5aae` | 357 |
| `InducedMatching.lean` | `83ef9c5fc98b7f03d629cf71d8d32e6fc62d3b14d2f4202eaa0b1dd3b3e3da8e` | 507 |
| `DisproofCriterion.lean` | `6d40c8bc062862736f436e3b3b42cb8f034c7316ad3e03faba3115c9a660ec37` | 194 |
| `MultiApex.lean` | `80a1d090df7bf622b2ce4efbe9f387a76b20e9fce03f39d8260a9a265300c6ae` | 1324 |
| `Solution.lean` | `68de2218413986e3f7f1d3e48ebdb4a59b776a6e1a49774b913fdbfe98f6a960` | 30 |
| `comparator.json` | `7b18e2e79f742aa78b2312a4defb10c95fad99adbe454d79709547e68c0ffa0a` | 28 |
| `formalization.yaml` | `861934640a4a68528e2425c170300b28061c723c69f65f31ec531341e7180e9b` | 293 |
| `lakefile.toml` | `74f68237e176cf102b8289f5c1b306915f4f1dab4d9082cdcefb5ee901f930e3` | 39 |
| `lake-manifest.json` | `70e355a5eb57fef9a297fbc07caa755742264df034c334a0f0ee6619e3946a7c` | 95 |
| `lean-toolchain` | `db7bb24b756d745bbde83fe92718b51bd3625dae3701ba0f598d0eedcd3f3028` | 1 |
| `README.md` | `5a28e9c9023192b2357a6fd309b09589556754be56ea2f4909f5c321cce544a4` | 68 |
| `verify.sh` | `46b3999bc015de0bf06dac163ee9b615ab180c4c00602ff022fb5d7ff61c5859` | 44 |

## Reproduce Locally

```bash
bash verify.sh
```
