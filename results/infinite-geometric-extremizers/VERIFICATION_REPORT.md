# Verification Report: Infinite Families of Sharp Width-4 Projective-Line Extremizers

**Verification Date:** 2026-12-03  
**Pinned Lean Toolchain:** `leanprover/lean4:v4.28.0`  
**Pinned Mathlib Commit:** `leanprover-community/mathlib4` `v4.28.0` (`8f9d9cff6bd728b17a24e163c9402775d9e6a365`)

## Measured Verification Outputs

1. **Lake Build (`bash verify.sh` step 1/4):**
   - Result: `Build completed successfully (2160 jobs).` across `Challenge`, `Interface`, `Blocker`, `Weight`, `Template18`, `CircleDesign`, `Gluing`, and `Solution` (only the three expected `declaration uses 'sorry'` warnings in `Challenge.lean`; zero warnings across all proof modules under `warningAsError = true`).
   - Every committed `.lean` file begins with `module` (`PalomarPolicy/CONTRIBUTING.md` §2.1 compliant), with `Challenge.lean` at `85` lines (`<= 1,000` lines) and all proof modules well under `1,000` lines each.
2. **Cross-Environment `Challenge` vs. `Solution` Comparator & Transitive Axiom Audit (step 2/4):**
```text
OK: InfiniteGeometricExtremizers.exists_sharp_width_four_projective_line | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: InfiniteGeometricExtremizers.exists_exact_4_7_family | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: InfiniteGeometricExtremizers.refutes_conjecture_8_3_width_four_infinitely_many | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
COMPARATOR_AUDIT_PASS: 3 theorem(s) verified between Challenge and Solution.
```
3. **Direct `#print axioms` Check on `Solution` (step 3/4):**
```text
'InfiniteGeometricExtremizers.exists_sharp_width_four_projective_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'InfiniteGeometricExtremizers.exists_exact_4_7_family' depends on axioms: [propext, Classical.choice, Quot.sound]
'InfiniteGeometricExtremizers.refutes_conjecture_8_3_width_four_infinitely_many' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
4. **Fresh Independent Kernel Replay (`lean4checker --fresh Solution`, step 4/4):**
```text
Searching for modules matching: [Solution]
Found 1 modules to check
VERIFY_PASS: infinite-geometric-extremizers
Exit code: 0
```
5. **Privacy, Hygiene, Palomar `module` & `formalization.yaml` (`v0.4`) Schema Audit:**
   - `0` forbidden tokens (`sorry`, `admit`, custom `axiom`, `native_decide`, `implemented_by`, `unsafe`, private paths, or internal references) in any proof module or package artifact.
   - `formalization.yaml` validated cleanly against `mathlib-initiative/formalization.yaml` `v0.4.schema.json`.

## Pinned File Checksums (SHA-256)

| File | SHA-256 | Lines |
| --- | --- | :---: |
| `Challenge.lean` | `c35bb4f550ec7e2b86b9d62fa7458f63206cfdba8667094aae06e48386b5044c` | 85 |
| `Interface.lean` | `7776c7d3e857efbe8186a9698b5cf59212a830cb7281fdcc72494693ec681f47` | 59 |
| `Blocker.lean` | `477d6935056ea1f8d3b76cfb6d90fbc7212bbb219a09f1bd4a82dedc1f0ab1f7` | 165 |
| `Weight.lean` | `0a7db52c3d579d61097b408871657cb1713e4c2a089d9655b8ee1fcbcf0124b1` | 181 |
| `Template18.lean` | `383527d8c2ad7c538a762e3487487c3fee6eedf6bb787da4e81d307f118bad44` | 895 |
| `CircleDesign.lean` | `5ba8819d78a767958ae86c89ac11b4b9545488a2d76d1daeaa2cc3ecc53d8f3b` | 353 |
| `Gluing.lean` | `dd8ead74b64cea44b889d6be1948d38e3058ab5b0e3b82b7ef49f5653a80da24` | 375 |
| `Solution.lean` | `f8ef8d74d2a9e9e29df9cd326ea0d7eb59dd5cee9791ef8723c302ee213840cf` | 115 |
| `README.md` | `1ea4a67333c5e8b115f3c56770d9b78a0cd29dc897ca6c5e13ed60550c764b15` | 27 |
| `comparator.json` | `3938970e916bcc6cf3322cefc5f6688016169d67430fe7e570063ead21e86118` | 15 |
| `formalization.yaml` | `e804d3c3bfe05b9ff1b94068a6818b1bfbeeea22a3e5c149510e7277344a0955` | 149 |
| `lakefile.toml` | `5b604a343fd4660cdaecc39573ad48de4056a34a7c1ab3f4154fe152a8eafb98` | 43 |
| `lake-manifest.json` | `5443b080c7a282ab4b387c81ecea0a398e0c69f178999f8f21b997d42446d812` | 95 |
| `lean-toolchain` | `db7bb24b756d745bbde83fe92718b51bd3625dae3701ba0f598d0eedcd3f3028` | 1 |
| `verify.sh` | `7ed5881528e258b3a5f92b4db289ac064020bd2b5c36b54cea0345314ed9786e` | 31 |

## Reproduce Locally

```bash
bash verify.sh
```
