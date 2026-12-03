# Verification Report: Erdős #600 Consecutive-Interval Gaps, Partial Duplication-and-Repair, Weighted Relative Divergence, and Structural Reductions

**Verification Date:** 2026-12-03  
**Pinned Lean Toolchain:** `leanprover/lean4:v4.28.0`  
**Pinned Mathlib Commit:** `leanprover-community/mathlib4` `v4.28.0` (`8f9d9cff6bd728b17a24e163c9402775d9e6a365`)

## Unconditional Status

Zero external mathematical premises, zero custom Lean axioms, and zero unformalized hypotheses are used. All eight theorems — `Erdos600Intervals.e_eq_sInf_erdos600Prop`, `Erdos600Intervals.partial_duplication_repair`, `Erdos600Intervals.density_tendsto_zero`, `Erdos600Intervals.density_behrend_lower_bound` (with explicit Behrend constant `4` from Mathlib's `ruzsaSzemerediNumberNat_asymptotic_lower_bound`), `Erdos600Intervals.consecutive_interval_gap`, `Erdos600Intervals.weighted_relative_divergence`, `Erdos600Intervals.structural_reduction_vertex_deletion`, and `Erdos600Intervals.structural_reduction_far_pair` — are proved **100% unconditionally** from stock Mathlib `v4.28.0`.

## Measured Verification Outputs

1. **Lake Build (`bash verify.sh` step 1/4, exit code `0`):**
   - Result: `Build completed successfully (2605 jobs).` (`Challenge`, `Defs`, `RepairLemma`, `Asymptotics`, `IntervalTransfer`, `StructuralReductions`, and `Solution`; zero warnings in all 6 proof modules under `warningAsError = true` and `autoImplicit = false`; only the 8 expected `sorry` warnings on lines 69, 75, 83, 88, 95, 103, 109, and 116 of `Challenge.lean`).
   - Every `.lean` file uses Lean's `module` header and `Challenge.lean` is `123` lines (`< 200`).
2. **Cross-Environment `Challenge` vs. `Solution` Comparator & Transitive Axiom Audit (step 2/4, exit code `0`):**
```text
OK: Erdos600Intervals.e_eq_sInf_erdos600Prop | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Erdos600Intervals.partial_duplication_repair | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Erdos600Intervals.density_tendsto_zero | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Erdos600Intervals.density_behrend_lower_bound | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Erdos600Intervals.consecutive_interval_gap | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Erdos600Intervals.weighted_relative_divergence | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Erdos600Intervals.structural_reduction_vertex_deletion | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Erdos600Intervals.structural_reduction_far_pair | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
COMPARATOR_AUDIT_PASS: 8 theorem(s) verified between Challenge and Solution.
```
3. **Direct `#print axioms` Check on `Solution` (step 3/4, exit code `0`):**
```text
'Erdos600Intervals.e_eq_sInf_erdos600Prop' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos600Intervals.partial_duplication_repair' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos600Intervals.density_tendsto_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos600Intervals.density_behrend_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos600Intervals.consecutive_interval_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos600Intervals.weighted_relative_divergence' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos600Intervals.structural_reduction_vertex_deletion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos600Intervals.structural_reduction_far_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
```
4. **Fresh Independent Kernel Replay (`lean4checker --fresh Solution`, step 4/4, exit code `0`):**
```text
Searching for modules matching: [Solution]
Found 1 modules to check
VERIFY_PASS: erdos-600-consecutive-intervals
```
5. **Privacy, Hygiene, Palomar `module` & `formalization.yaml` (`v0.4`) Schema Audit (`scripts/privacy_audit.py`):**
   - `0` forbidden tokens (`sorry`, `admit`, custom `axiom`, `native_decide`, `implemented_by`, private paths, or internal references in any proof module).
   - Validated against `mathlib-initiative/formalization.yaml` `v0.4` JSON Schema.

## Pinned File Checksums (SHA-256)

| File | SHA-256 | Lines |
| --- | --- | :---: |
| `Challenge.lean` | `3f80ee0f24f0dbe27247872271a630bb5ce935f83cfee31d9a78edc5a8e7e5bc` | 123 |
| `Defs.lean` | `a3724b047a393c77f3e01e53887f4278f2b70642877ec0edacc80151ffac8d84` | 174 |
| `RepairLemma.lean` | `eeb3fb3864ff81be916286c4fe5246579eaeafec41debec2b603c155a1ff4082` | 968 |
| `Asymptotics.lean` | `954cda7d8612e75dcb88318ba7b665ad5bbeebc046142d51477012995b82f09f` | 405 |
| `IntervalTransfer.lean` | `08e9c889d690bf121a648de26659185cd92b56ee7f0b5229f28f9bbc3c1c1815` | 1366 |
| `StructuralReductions.lean` | `76854599e50569beee4bd310572fdd2cd4e490c3e781a20e65179190ef260c71` | 758 |
| `Solution.lean` | `252de6703533bb3fd6c34677673eb5b6f29b56c8d498bab9a3bcaf7bd24318ba` | 22 |
| `comparator.json` | `cd621a10e5366a88cb6e834d83938e2d6c5f57ee963098df5a95ff7e3a939399` | 20 |
| `formalization.yaml` | `02b3283eee856c72f24d7b1ad10a6d5b59de019bcc7a86ef4c3f7897f7c08bed` | 200 |
| `lakefile.toml` | `2c470e54ed999fabb564364080fc2e69c9b64996b24655cd277fc0e5d99831a1` | 39 |
| `lake-manifest.json` | `e2d0a133dbeed59157bad1ffbdbd7c03145aff1b52a0c9cdd2929fbec3ca3ebe` | 95 |
| `lean-toolchain` | `db7bb24b756d745bbde83fe92718b51bd3625dae3701ba0f598d0eedcd3f3028` | 1 |
| `README.md` | `2105d04be0c50692edb7d256db8f9793fb4fed43db248809ab311e9ea42315d3` | 55 |
| `verify.sh` | `5f84be373def26383974cfa1df59aceb30985f2a76564434bf81fe8f406b91b4` | 36 |

## Reproduce Locally

```bash
bash verify.sh
```
