# Verification Report: Standalone Infinite Milliken–Taylor Theorem in Lean 4

**Verification Date:** 2026-12-03  
**Pinned Lean Toolchain:** `leanprover/lean4:v4.36.0`  
**Pinned Mathlib Commit:** `leanprover-community/mathlib4` `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)

## Measured Verification Outputs

1. **Lake Build (`lake build Challenge Solution` on Lean `v4.36.0`):**
   - Result: `Build completed successfully (1937 jobs).` (`Challenge` and `Solution`, zero warnings in `Solution` under `warningAsError = true`).
   - Every committed `.lean` file uses Lean's `module` header (`PalomarPolicy/CONTRIBUTING.md` §2.1 compliant).
2. **Cross-Environment `Challenge` vs. `Solution` Comparator & Transitive Axiom Audit:**
```text
OK: MillikenTaylor.milliken_taylor_canonical | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: MillikenTaylor.milliken_taylor | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
COMPARATOR_AUDIT_PASS: 2 theorem(s) verified between Challenge and Solution.
```
3. **Direct `#print axioms` Check on `Solution`:**
```text
'MillikenTaylor.milliken_taylor_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
'MillikenTaylor.milliken_taylor' depends on axioms: [propext, Classical.choice, Quot.sound]
```
4. **Independent Kernel Replay:**
   - The current `v4.36.0` proof is verified by the official `PalomarRegistry/PalomarSubmission` reusable workflow (Comparator + `lean4export` + NanoDa independent kernel checker).
   - An earlier historical revision targeting Lean `v4.28.0` (`899` jobs) also passed `lean4checker --fresh Solution` (exit `0`) before the upgrade to Lean `v4.36.0`.
5. **Privacy, Hygiene, Palomar `module` & `formalization.yaml` (`v0.4`) Schema Audit (`scripts/privacy_audit.py`):**
   - `0` forbidden tokens (`sorry`, `admit`, custom `axiom`, `native_decide`, `implemented_by`, private paths, or harness references in any proof module).
   - Validated against `mathlib-initiative/formalization.yaml` `v0.4.schema.json`.

## Pinned File Checksums (SHA-256)

| File | SHA-256 | Lines |
| --- | --- | :---: |
| `Challenge.lean` | `e329a2d2094fa511cac72cbca4a2cd5beff957440521eb4b7545ef98a0836b2d` | 56 |
| `Solution.lean` | `55d0b69b32dd37294ba893677a2e823f623ce61780326962498e3f96d99714b2` | 502 |
| `comparator.json` | `765aee55b979bf12bd22b2841300855447e1077f8d860fb20462bbff7f4d6c74` | 14 |
| `lakefile.toml` | `c9756b904359455e7d8d674db0505e15d19c04a8b96e00afbd94ff83e8fddb38` | 19 |
| `lake-manifest.json` | `d783bf6f762e34a31f80bd11e8fe318afb8d644b531de4a2890d1d91e69a5030` | 96 |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` | 1 |

## Reproduce Locally

```bash
bash verify.sh
```
