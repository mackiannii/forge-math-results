# Verification Report: Unconditional Extremizer Rigidity, Minimum-Palette Steiner Partition, and Prime Obstruction

**Verification Date:** 2026-12-03  
**Pinned Lean Toolchain:** `leanprover/lean4:v4.28.0`  
**Pinned Mathlib Commit:** `leanprover-community/mathlib4` `v4.28.0` (`8f9d9cff6bd728b17a24e163c9402775d9e6a365`)

## Unconditional Status

Zero external mathematical premises and zero custom Lean axioms are used. Every theorem — including Allagan et al. Theorem 2.2 eq. (4) (`branching_tree_extension_bound`), the charging proof of Lemma 7.9 (`lemma79_lower_bound`), the instance-wise local-exchange equality characterization (`equality_iff_local_exchange` and `equality_implies_card_balance`), the minimum exterior-palette bound (`minimum_palette_lower_bound`), the minimum-palette Steiner-partition equivalence (`minimum_palette_iff_steiner_partition`), and the arithmetic prime obstruction (`steiner_minimum_palette_forces_prime`, `composite_palette_strict_lower_bound`, and `equality_palette_ge_7_at_4_4`) — is proved unconditionally from stock Mathlib `v4.28.0`.

## Measured Verification Outputs

1. **Lake Build (`bash verify.sh` step 1/4):**
   - Result: `Build completed successfully (1023 jobs).` (`Challenge`, `Defs`, `BranchingBound`, `Lemma79`, `MinimumPalette`, `SteinerConverse`, `PrimeObstruction`, and `Solution`; zero warnings in all 7 proof libraries under `warningAsError = true` and `autoImplicit = false`; only the 9 expected `sorry` warnings in `Challenge.lean`).
   - Every committed `.lean` file uses Lean's `module` header (`PalomarPolicy/CONTRIBUTING.md` §2.1 compliant; `Challenge.lean` is `215` lines).
2. **Cross-Environment `Challenge` vs. `Solution` Comparator & Transitive Axiom Audit (step 2/4):**
```text
OK: ExtremizerRigidity.branching_tree_extension_bound | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: ExtremizerRigidity.lemma79_lower_bound | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: ExtremizerRigidity.equality_iff_local_exchange | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: ExtremizerRigidity.equality_implies_card_balance | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: ExtremizerRigidity.minimum_palette_lower_bound | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: ExtremizerRigidity.minimum_palette_iff_steiner_partition | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: ExtremizerRigidity.steiner_minimum_palette_forces_prime | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: ExtremizerRigidity.composite_palette_strict_lower_bound | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: ExtremizerRigidity.equality_palette_ge_7_at_4_4 | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
COMPARATOR_AUDIT_PASS: 9 theorem(s) verified between Challenge and Solution.
```
3. **Direct `#print axioms` Check on `Solution` (step 3/4):**
```text
'ExtremizerRigidity.branching_tree_extension_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExtremizerRigidity.lemma79_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExtremizerRigidity.equality_iff_local_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExtremizerRigidity.equality_implies_card_balance' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExtremizerRigidity.minimum_palette_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExtremizerRigidity.minimum_palette_iff_steiner_partition' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExtremizerRigidity.steiner_minimum_palette_forces_prime' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExtremizerRigidity.composite_palette_strict_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ExtremizerRigidity.equality_palette_ge_7_at_4_4' depends on axioms: [propext, Classical.choice, Quot.sound]
```
4. **Fresh Independent Kernel Replay (`lean4checker --fresh Solution`, step 4/4):**
```text
Searching for modules matching: [Solution]
Found 1 modules to check
VERIFY_PASS: extremizer-rigidity
Exit code: 0
```
5. **Privacy, Hygiene, Palomar `module` & `formalization.yaml` (`v0.4`) Schema Audit (`scripts/privacy_audit.py`):**
   - `0` forbidden tokens (`sorry`, `admit`, custom `axiom`, `native_decide`, `implemented_by`, private paths, or harness references in any proof module).
   - Validated against `mathlib-initiative/formalization.yaml` `v0.4` JSON Schema.

## Pinned File Checksums (SHA-256)

| File | SHA-256 | Lines |
| --- | --- | :---: |
| `Challenge.lean` | `72c4198453f9ac221dddaa3508d5cdf1595e21a613117a482ee2a533de56a9ff` | 215 |
| `Defs.lean` | `736de55f870c6d444d834914a7fd82c452590d5fc0130a2cab198a04feeee1b2` | 104 |
| `BranchingBound.lean` | `557efa59887adc30053fb311994bb2b88a53d841a90941756545e4b85fb66ce8` | 307 |
| `Lemma79.lean` | `d801bea0833c4aa7e9384487e26812dc44c12883d91d077831b5f651fbce2ab7` | 1141 |
| `MinimumPalette.lean` | `3710c9fe8e39ccceb45f345978e02b59cb91f30b8042f526ed66e99a7a769510` | 613 |
| `SteinerConverse.lean` | `4060ffef87da783552f5fc3d572b7c72b31a013b9b33f108323737f093e0bd15` | 552 |
| `PrimeObstruction.lean` | `ff4cbf1b9f3dde7f74fe652699b0de2ef1cf0c483acee0aa85c2e2893ffbf95a` | 217 |
| `Solution.lean` | `881fa4f120a2594ca619348a48c5131e39ee3ad41a508afafe05da92db593e75` | 58 |
| `comparator.json` | `1983c17c5f39f7256cd52250678faa1f4d7116fa810b372250d1298179711521` | 21 |
| `formalization.yaml` | `049973cc980145201c8786f9b8f27c174f1b0bc223f376bfc8dfd01f4e2349e` | 210 |
| `lakefile.toml` | `e7d02215fa60b58f877c5e99430069d0c89791272e1e0ccd8d1c545b0ec9f8c4` | 43 |
| `lake-manifest.json` | `e8c0f9b0ee0c359fba76628b67880e7b97998e7068314a870dc12b75d65346f3` | 95 |
| `lean-toolchain` | `db7bb24b756d745bbde83fe92718b51bd3625dae3701ba0f598d0eedcd3f3028` | 1 |
| `README.md` | `9f7797a3c1201fa93261e7ac505643c4309c5973c4fea1d27bd50c6079cb2e4d` | 52 |
| `verify.sh` | `5a27335b696a831ec410773018859b7defff7422aba6e54c0b634b6c3ffa4874` | 37 |

## Reproduce Locally

```bash
bash verify.sh
```
