# Verification Report: Standalone Infinite Milliken–Taylor Theorem in Lean 4

**Verification Date:** 2026-12-03  
**Pinned Lean Toolchain:** `leanprover/lean4:v4.28.0`  
**Pinned Mathlib Commit:** `leanprover-community/mathlib4` `v4.28.0` (`8f9d9cff6bd728b17a24e163c9402775d9e6a365`)

## Measured Verification Outputs

1. **Lake Build (`bash verify.sh` step 1/4):**
   - Result: `Build completed successfully` — 899 jobs (`Challenge` and `Solution`, zero warnings in `Solution` under `warningAsError = true`).
   - Every committed `.lean` file uses Lean's `module` header (`PalomarPolicy/CONTRIBUTING.md` §2.1 compliant).
2. **Cross-Environment `Challenge` vs. `Solution` Comparator & Transitive Axiom Audit (step 2/4):**
```text
OK: MillikenTaylor.milliken_taylor_canonical | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: MillikenTaylor.milliken_taylor | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
COMPARATOR_AUDIT_PASS: 2 theorem(s) verified between Challenge and Solution.
```
3. **Direct `#print axioms` Check on `Solution` (step 3/4):**
```text
'MillikenTaylor.milliken_taylor_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
'MillikenTaylor.milliken_taylor' depends on axioms: [propext, Classical.choice, Quot.sound]
```
4. **Fresh Independent Kernel Replay (`lean4checker --fresh Solution`, step 4/4):**
```text
Searching for modules matching: [Solution]
Found 1 modules to check
Exit code: 0
```
5. **Privacy, Hygiene, Palomar `module` & `formalization.yaml` (`v0.4`) Schema Audit (`scripts/privacy_audit.py`):**
   - `0` forbidden tokens (`sorry`, `admit`, custom `axiom`, `native_decide`, `implemented_by`, private paths, or harness references in any proof module).
   - Validated against `mathlib-initiative/formalization.yaml` `v0.4.schema.json`.

## Pinned File Checksums (SHA-256)

| File | SHA-256 | Lines |
| --- | --- | :---: |
| `Challenge.lean` | `e329a2d2094fa511cac72cbca4a2cd5beff957440521eb4b7545ef98a0836b2d` | 56 |
| `Solution.lean` | `5eda9d022f7a1fbe5e1dc5f3aeefb6baa66d05fe4e201c1fc2e4cee95fbe25c0` | 625 |
| `comparator.json` | `765aee55b979bf12bd22b2841300855447e1077f8d860fb20462bbff7f4d6c74` | 14 |
| `formalization.yaml` | `826b45b03048677404f62d708a4e9a2218cb1bd577dea887e1c7c7bc0c7a1e24` | 119 |
| `lakefile.toml` | `1058f3e8af33192d88c716d459cc13871cda4d39ed4c35c9c6c079f508c85958` | 19 |
| `lake-manifest.json` | `89a10709e4ca4e5de092cd7e3a94a140eca1b8c4f650c4d35318ab48b28cd961` | 95 |
| `lean-toolchain` | `db7bb24b756d745bbde83fe92718b51bd3625dae3701ba0f598d0eedcd3f3028` | 1 |

## Reproduce Locally

```bash
bash verify.sh
```
