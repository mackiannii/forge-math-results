# Verification Report: Critical Supports in the Trace-One Schrijver SDP

**Verification Date:** 2026-12-03  
**Pinned Lean Toolchain:** `leanprover/lean4:v4.28.0`  
**Pinned Mathlib Commit:** `leanprover-community/mathlib4` `v4.28.0` (`8f9d9cff6bd728b17a24e163c9402775d9e6a365`)

## Explicit Disclosure of Axioms and Scope

Zero custom Lean axioms and zero external mathematical premises are used (`#print axioms` reports only `[propext, Classical.choice, Quot.sound]`). The Lean proof covers the 6-vertex, 10-edge witness (`overline{P_6}`), full disproof `SchrijverCritical.verified_disproof`, partial breakthrough `SchrijverCritical.verified_partial`, CP identity `SchrijverCritical.cp_optimal_eq_13_14`, and infinite 3-colorable obstruction family `SchrijverCritical.family_obstruction`. The 5-vertex lower bound (`minimum-order.md`) and 9-edge structural reduction (`nine-edge-certificate.md`, backed by integer checker `nine_edge_certificate.py`) are accompanying informal/computational documents.

## Measured Verification Outputs

1. **Lake Build (`bash verify.sh` step 1/4):**
   - Result: `Build completed successfully (2607 jobs).` (`Challenge`, all `4` `SchrijverCritical.*` modules, and `Solution`; zero warnings in `SchrijverCritical.*` and `Solution` under `warningAsError = true` and `autoImplicit = false`).
   - Every committed `.lean` file uses Lean's `module` header (`PalomarPolicy` §2.1 compliant).
2. **Cross-Environment `Challenge` vs. `Solution` Comparator & Transitive Axiom Audit (step 2/4):**
```text
OK: SchrijverCritical.verified_disproof | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: SchrijverCritical.verified_partial | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: SchrijverCritical.cp_optimal_eq_13_14 | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: SchrijverCritical.family_obstruction | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
COMPARATOR_AUDIT_PASS: 4 theorem(s) verified between Challenge and Solution.
```
3. **Direct `#print axioms` Check on `Solution` (step 3/4):**
```text
'SchrijverCritical.verified_disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
'SchrijverCritical.verified_partial' depends on axioms: [propext, Classical.choice, Quot.sound]
'SchrijverCritical.cp_optimal_eq_13_14' depends on axioms: [propext, Classical.choice, Quot.sound]
'SchrijverCritical.family_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
```
4. **Fresh Independent Kernel Replay (`lean4checker --fresh Solution`, step 4/4):**
```text
Searching for modules matching: [Solution]
Found 1 modules to check
Exit code: 0
```
5. **9-Edge Integer Certificate Check (`python3 nine_edge_certificate.py`):**
```text
trace=81, sum=243, edges=9, distinguished vertex=4, triangles= [(0, 3, 5), (1, 2, 5), (1, 3, 5)]
Exit code: 0
```

## Pinned File Checksums (SHA-256)

| File | SHA-256 |
| --- | --- |
| `Challenge.lean` | `b71b859a095a7e1cfa51003f50461c5ddb2736e1dcebd3f37183dbbf3dc9e1eb` |
| `Solution.lean` | `2574801bfc9a3d6934c00c27423b1910bbf3458b08633af861754eba3e5767ac` |
| `comparator.json` | `d11320b3755c07e75c8dd0b201ca6493b978baf6ba407f50c535b2cbaa61b448` |
| `formalization.yaml` | `77c8677a3b092bfa9687a2f86f3779855de05ec232b6badc8f0623450066bdfb` |
| `lakefile.toml` | `fac4dc35d416abde3f5ffe53c087ba1649e936cc58617c54f24a6e9943c4fb8d` |
| `lake-manifest.json` | `9ab4980b3584185fb8ab7be4041b1746d2d720617dfe949276f08acbb02778be` |
| `lean-toolchain` | `db7bb24b756d745bbde83fe92718b51bd3625dae3701ba0f598d0eedcd3f3028` |
| `verify.sh` | `dc22afddc782aa049e5bb87262c8c86cf1b92ae3f7592e6520b5511000a49267` |
| `SchrijverCritical/Defs.lean` | `84eede1790811f559fb4d46b3f52d29d4dc530086ec67af87e95947152ade466` |
| `SchrijverCritical/Family.lean` | `a5c73bb1868e4a9f6b697023d8ec9fbfe2aff7383c9734fbc60a112a246141d5` |
| `SchrijverCritical/Full.lean` | `8b8e789b2c05304fe2040e86e4a4a2a222e6a5887d50d6b450ac53f70ed06cd0` |
| `SchrijverCritical/Partial.lean` | `d70d8f878560eca70e413072ad8b6c31adb470f710cff5568873bb9e4858c847` |
| `full-proof-note.md` | `bc850fce15080ae1c688feea9f1e51b9ac8d8506535bd6faa418e57cc021711b` |
| `minimum-order.md` | `75fd9a9ece034b26d22078bb9627069c6c668d36fda1cd391747f6b5f3dbf32a` |
| `nine-edge-certificate.md` | `5675143f582299ea99fb44f41722860ea0da80eb102b5a1656340b45703c131d` |
| `nine_edge_certificate.py` | `819e2f873f68d3bdeb714f6703705bcf89e7fdbe5316b74e7feb508efae94f3d` |

## Reproduce Locally

```bash
bash verify.sh
python3 nine_edge_certificate.py
```
