# Verification Report: Erdős Problem #895 (`Erdos895.erdos_895.variants.hindman` — Independent Rediscovery & Modular Formalization)

**Verification Date:** 2026-12-03  
**Pinned Lean Toolchain:** `leanprover/lean4:v4.28.0`  
**Pinned Mathlib Commit:** `leanprover-community/mathlib4` `v4.28.0` (`8f9d9cff6bd728b17a24e163c9402775d9e6a365`)

## Measured Verification Outputs

1. **Lake Build (`bash verify.sh` step 1/4):**
   - Result: `Build completed successfully` — 1152 jobs (`Challenge`, `MillikenTaylor`, `TriangleGadget`, `Compactness`, `Solution`, zero warnings in all proof modules under `warningAsError = true`).
   - Every committed `.lean` file uses Lean's `module` header (`PalomarPolicy/CONTRIBUTING.md` §2.1 compliant).
2. **Cross-Environment `Challenge` vs. `Solution` Comparator & Transitive Axiom Audit (step 2/4):**
```text
OK: Erdos895.erdos_895.variants.hindman | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
COMPARATOR_AUDIT_PASS: 1 theorem(s) verified between Challenge and Solution.
```
3. **Direct `#print axioms` Check on `Solution` (step 3/4):**
```text
'Erdos895.erdos_895.variants.hindman' depends on axioms: [propext, Classical.choice, Quot.sound]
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
| `Challenge.lean` | `934015a7aeceb3e93eeb607b659f9c031e772d7f1727e025c35bab61d73ebba7` | 47 |
| `MillikenTaylor.lean` | `b957a94e90198e049fc6cef1c76c2bd9cf8098619c0850efda0f4b0aa28d994c` | 688 |
| `TriangleGadget.lean` | `e3af99bf8c5b79eb54fb5fba60b68aa09a2ed08d4172039104443202884dae7d` | 1037 |
| `Compactness.lean` | `f63a46e0cc761c77491eb43ce7c797733691f2b455454288b6f2d8a929fa794d` | 167 |
| `Solution.lean` | `90301a6dc7d7ad06fe9d3aff659eefc015e418c982795dd9bc666455aadb45ee` | 50 |
| `comparator.json` | `c7251e1b05631981ad91214c379ef9577d900962ecd8883291b7e156b0c2b662` | 13 |
| `formalization.yaml` | `7f4eb4ad9fc0b094799bdf08e772132eab86aa0a9ee7815354bedb095c631bb7` | 162 |
| `lakefile.toml` | `0a670c570946f26f13d9341308b2581e2f689ae59fe78b346ed16e8738d76988` | 31 |
| `lake-manifest.json` | `a9b252396a46450ce2f0ff80f9b8243aaf71d0f7259ebfb7c250b25f24503221` | 95 |
| `lean-toolchain` | `db7bb24b756d745bbde83fe92718b51bd3625dae3701ba0f598d0eedcd3f3028` | 1 |

## Reproduce Locally

```bash
bash verify.sh
```
