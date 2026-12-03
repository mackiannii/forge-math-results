# Verification Report: General Sharp Adjunction (`d / (s + d - 1)` for All `1 ≤ d ≤ s`)

**Verification Date:** 2026-12-03  
**Pinned Lean Toolchain:** `leanprover/lean4:v4.28.0`  
**Pinned Mathlib Commit:** `leanprover-community/mathlib4` `v4.28.0` (`8f9d9cff6bd728b17a24e163c9402775d9e6a365`)

## Explicit Disclosure of Published Unformalized Mathematical Premises

Zero custom Lean axioms are used. Two published theorems are passed explicitly as Lean theorem hypotheses:
1. `Sharp.Tile.CompleteDesignExistence`: Complete-host, multiplicity-one case of Glock, Kühn, Lo, and Osthus, *The Existence of Designs via Iterative Absorption: Hypergraph F-Designs for Arbitrary F*, *Memoirs of the AMS* 284 (2023), no. 1406, Theorem 1.1 (`arXiv:1611.06827`).
2. `lower : Sharp.BoundAt s d (d / (s + d - 1))`: Universal lower bound of Allagan et al., `arXiv:2612.00371v1`, Lemma 7.9.

## Measured Verification Outputs

1. **Lake Build (`bash verify.sh` step 1/4):**
   - Result: `Build completed successfully` — `1508` jobs (`Challenge`, all `13` `SharpAdj.*` modules, and `Solution`; zero warnings in `SharpAdj.*` and `Solution` under `warningAsError = true`).
   - Every committed `.lean` file uses Lean's `module` header (`PalomarPolicy/CONTRIBUTING.md` §2.1 compliant).
2. **Cross-Environment `Challenge` vs. `Solution` Comparator & Transitive Axiom Audit (step 2/4):**
```text
OK: Sharp.factor_dichotomy | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Sharp.theorem_from_GKLO | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Sharp.indexed_counterexamples | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Sharp.exponential_bound_iff | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
OK: Sharp.best_constant | statement_match=EXACT | axioms=[Quot.sound, Classical.choice, propext]
COMPARATOR_AUDIT_PASS: 5 theorem(s) verified between Challenge and Solution.
```
3. **Direct `#print axioms` Check on `Solution` (step 3/4):**
```text
'Sharp.factor_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sharp.theorem_from_GKLO' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sharp.indexed_counterexamples' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sharp.exponential_bound_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Sharp.best_constant' depends on axioms: [propext, Classical.choice, Quot.sound]
```
4. **Fresh Independent Kernel Replay (`lean4checker --fresh Solution`, step 4/4):**
```text
Searching for modules matching: [Solution]
Found 1 modules to check
Exit code: 0
```

## Pinned File Checksums (SHA-256)

| File | SHA-256 |
| --- | --- |
| `Challenge.lean` | `a64e3a584a589d40b10b6de61c9a4706e10818137ce7e7e6a92e43cfc458781a` |
| `Solution.lean` | `9f308aeb0a0d7160392642f20cf0e5944f40c1749903b0cd5560349f77fbd073` |
| `comparator.json` | `406b63ef46b875a76ceaa48e38b02d761911b1f5af1274c343869add5ba5a826` |
| `formalization.yaml` | `df3b93e3b23b48394025944910b9cce87abe227d7b5caddf8179f9acb02d0b1f` |
| `SharpAdj/BestConstant.lean` | `f7632c7c3b419e071ba37da66f0fbcf4913b5ccbbfba6ba5de1323b75a2ce7cb` |
| `SharpAdj/Blocker.lean` | `2bd8ca053198ed25dbc00dccb89f03abee5839d7f09f96e56922720f7de2b8b0` |
| `SharpAdj/Comparison.lean` | `65e43097342f18531357a8eef489e6ac54fdf62dc329b26077ef7bdcc25f47b6` |
| `SharpAdj/DesignInput.lean` | `d8d789ed494d553c3e86582837fe4eeb7b039ba57601abffe3d2946a6f204c86` |
| `SharpAdj/EndpointData.lean` | `a12c95da6bea0a7c75b8b1a25521caee5b105de04b0f1235d500bc5d7a814d0c` |
| `SharpAdj/Endpoints.lean` | `b85881dc6f223d50f74e9ca3b9251279cbe2d75987f2019b8211875e20bfcdbc` |
| `SharpAdj/Interface.lean` | `6a9520aeef7744d000e35c6e5ca54c4fa9e0c1b6b0ac75694211cc624dec4eb4` |
| `SharpAdj/SharpConsequences.lean` | `d25ed5c98dd92a67a8a26c14376e16ad2462b14584a7836cd08cc5dd98006f54` |
| `SharpAdj/SharpTheorem.lean` | `5e64f5f451491d529ce0de0cd3a0b99f4df8fc9e3f42483a08ffb52c8dc3e5e0` |
| `SharpAdj/Tile.lean` | `ca22de4a621cf0d98b2a166d24d29a08f8a0f7a0c3aded4fd34d1f24bfeab4bc` |
| `SharpAdj/TileCount.lean` | `29d3093e5b387cfa1d79fd5c55436d1c2703117a46ef2c187216065b9d7971f3` |
| `SharpAdj/TileLocal.lean` | `3f6db7faaffa64c5371d8258271b0adb6e94912c9ab0cadb50973341bfe7ca89` |
| `SharpAdj/Weight.lean` | `069de1c84698736b774a846270ae0d2f2eccaf877f674bd6129860dd6cfbc7c3` |

## Reproduce Locally

```bash
bash verify.sh
```
