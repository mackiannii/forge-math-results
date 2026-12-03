# Verification Report: Exact `3/5` Sharpness of Allagan et al. Lemma 7.9 at `s = d = 3`

**Verification Date:** 2026-12-03  
**Pinned Lean Toolchain:** `leanprover/lean4:v4.28.0`  
**Pinned Mathlib Commit:** `leanprover-community/mathlib4` `v4.28.0` (`8f9d9cff6bd728b17a24e163c9402775d9e6a365`)

## Measured Verification Outputs

1. **Lake Build (`bash verify.sh` step 1/4):**
   - Result: `Build completed successfully` — 1493 jobs (`Challenge` and `Solution`, zero warnings in `Solution` under `warningAsError = true`).
   - Every committed `.lean` file uses Lean's `module` header (`PalomarPolicy/CONTRIBUTING.md` §2.1 compliant).
2. **Cross-Environment `Challenge` vs. `Solution` Comparator & Transitive Axiom Audit (step 2/4):**
```text
OK: AllaganSharpness35.exact_sharpness_3_5 | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: AllaganSharpness35.refutes_sharp_adjunction_conjecture | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: AllaganSharpness35.allagan_sharpness_3_5 | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: AllaganSharpness35.exists_exact_sharpness_3_5 | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
COMPARATOR_AUDIT_PASS: 4 theorem(s) verified between Challenge and Solution.
```
3. **Direct `#print axioms` Check on `Solution` (step 3/4):**
```text
'AllaganSharpness35.exact_sharpness_3_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'AllaganSharpness35.exists_exact_sharpness_3_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'AllaganSharpness35.allagan_sharpness_3_5' depends on axioms: [propext, Classical.choice, Quot.sound]
'AllaganSharpness35.refutes_sharp_adjunction_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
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
| `Challenge.lean` | `f0281463ae4b107db4b4efefb73ffa3d154dd9f6bb6a720c489416dc5132b450` | 103 |
| `Solution.lean` | `41c9bbb7ef9547bd12eb9e2650f4a9621ca277b51808b441bf8ce9696e0f14d0` | 499 |
| `comparator.json` | `0f103bed90e8978e797aabdc5d63c0c7674ab31beaea01e96bdb039aefc8edcb` | 16 |
| `formalization.yaml` | `d54b33b0cda06e28a709f8c28ad82b71e2fccd7351e55c66ff579e0deeb1c072` | 147 |
| `lakefile.toml` | `d6b17087c6be7aa8454b2ddf8c5dbd3d839bb17ecf0f5fa7ea6cba9862375ab9` | 19 |
| `lake-manifest.json` | `9ab4980b3584185fb8ab7be4041b1746d2d720617dfe949276f08acbb02778be` | 95 |
| `lean-toolchain` | `db7bb24b756d745bbde83fe92718b51bd3625dae3701ba0f598d0eedcd3f3028` | 1 |

## Reproduce Locally

```bash
bash verify.sh
```
