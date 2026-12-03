# Verification Report: Erdős #600(ii) Induced-Matching Construction, Tail-Density Record Orders, Exact Disproof Criterion, and Canonical Degree Bound

**Verification Date:** 2026-12-03  
**Pinned Lean Toolchain:** `leanprover/lean4:v4.28.0`  
**Pinned Mathlib Commit:** `leanprover-community/mathlib4` `v4.28.0` (`8f9d9cff6bd728b17a24e163c9402775d9e6a365`)

## Unconditional Status

Zero external mathematical premises, zero custom Lean axioms, and zero unformalized hypotheses are used. All nine theorems — `Erdos600InducedMatching.e_eq_sInf_erdos600Prop`, `Erdos600InducedMatching.density_tendsto_zero`, `Erdos600InducedMatching.canonical_matching_is_induced_and_disjoint`, `Erdos600InducedMatching.induced_matching_extension_admissible_and_card`, `Erdos600InducedMatching.F3_ge_of_induced_matchings`, `Erdos600InducedMatching.exists_infinitely_many_tail_record_orders`, `Erdos600InducedMatching.induced_matching_disproves_part_ii`, `Erdos600InducedMatching.induced_matching_proportional_disproof`, and `Erdos600InducedMatching.part_ii_implies_canonical_degree_bound` — are proved **100% unconditionally** from stock Mathlib `v4.28.0`.

## Measured Verification Outputs

1. **Lake Build (`bash verify.sh` step 1/4, exit code `0`):**
   - Result: `Build completed successfully (2029 jobs).` (`Challenge`, `Defs`, `Asymptotics`, `InducedMatching`, `DisproofCriterion`, and `Solution`; zero warnings in all 5 proof modules under `warningAsError = true` and `autoImplicit = false`; only the 9 expected `sorry` warnings on lines 97, 101, 106, 117, 133, 142, 146, 158, and 171 of `Challenge.lean`).
   - Every `.lean` file uses Lean's `module` header and `Challenge.lean` is `180` lines (`< 200`).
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
COMPARATOR_AUDIT_PASS: 9 theorem(s) verified between Challenge and Solution.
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
| `Challenge.lean` | `ed3325112132054b08053685c62f4e7383c74bed274f3e6e4bfceebfc3bd6b66` | 180 |
| `Defs.lean` | `d353ff1f465749faa43edf3ed650565da3ecadecf0ba3a50ab1b8685bb739893` | 290 |
| `Asymptotics.lean` | `3ae3cbce120b034216025b5f0ed29af82ad30bd12fd9570241f738b11f0d5aae` | 357 |
| `InducedMatching.lean` | `3146534c2f0722a388491b6e8fd58f2dd92c3c9e6e0e5a9a25b1b5d638ea7c90` | 489 |
| `DisproofCriterion.lean` | `6d40c8bc062862736f436e3b3b42cb8f034c7316ad3e03faba3115c9a660ec37` | 194 |
| `Solution.lean` | `5214413579c226e78d7f139b5962f9985fa66b9f58487203ac6947ce6913ba5c` | 22 |
| `comparator.json` | `d310fc5714a1c03c43962f3414d87eb6d770d96620781b9000a18ea90807accb` | 21 |
| `formalization.yaml` | `65a00019235034a9c45ad53f2440698023adf1b3fb6eba05ba71293d1a68c4c5` | 213 |
| `lakefile.toml` | `40dc501114012967d428aad6e94c5c3a45c8f9f59f569a30d02e504d1dbba970` | 35 |
| `lake-manifest.json` | `70e355a5eb57fef9a297fbc07caa755742264df034c334a0f0ee6619e3946a7c` | 95 |
| `lean-toolchain` | `db7bb24b756d745bbde83fe92718b51bd3625dae3701ba0f598d0eedcd3f3028` | 1 |
| `README.md` | `2ea53d23ed7d180f656dba58d5bbb412d681cdd1c3ac5833e8a7807666c8b719` | 51 |
| `verify.sh` | `31f8dc3dacb41be9e8a35d07a273c7ac6283f36170e3070ec7078dea0fa3759` | 37 |

## Reproduce Locally

```bash
bash verify.sh
```
