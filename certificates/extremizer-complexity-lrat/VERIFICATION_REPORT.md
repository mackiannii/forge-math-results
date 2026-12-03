# Verification Report — SAT/LRAT Extremizer Complexity Corpus

This report records actual measured verification commands, outputs, exit codes, corpus inventories, and release archive checksums for `certificates/extremizer-complexity-lrat/`. All local machine paths have been normalized to relative paths.

---

## 1. End-to-End Verification (`bash verify.sh`)

- **Command:** `cd certificates/extremizer-complexity-lrat && bash verify.sh`
- **Exit code:** `0`
- **Workers:** `8`

### Measured Stage Results

1. **Stage `[1/6]` — Compile `src/cdcl_lrat2.cpp` into temporary build directory (auto-removed on exit):**
   - `c++ -O3 -std=c++17 src/cdcl_lrat2.cpp -o <tmp>/cdcl_lrat2` succeeded cleanly.
2. **Stage `[2/6]` — 1-to-1 brute-force SAT encoding equivalence (`src/validate_encoding.py`, `src/q_top_compact.py`):**
   - `(2,2,2)`: `vars=13, clauses=36`, `SAT count=2, brute-force count=2`
   - `(2,2,3)`: `vars=46, clauses=161`, `SAT count=6, brute-force count=6`
   - `(3,2,3)`: `vars=21, clauses=70`, `SAT count=0, brute-force count=0`
   - `(3,2,4)`: `vars=78, clauses=334`, `SAT count=0, brute-force count=0`
   - `(3,3,4)`: `vars=52, clauses=197`, `SAT count=6, brute-force count=6`
   - `ALL VALIDATION TESTS PASSED 100%!`
   - `(3,2,5) q=3 solutions: full=0 compact=0`
3. **Stage `[3/6]` — Exact rational witnesses, elementary families, `L = O(1)` bounds, and witness SHA-256s:**
   - `Min (2,2,2)`: `|A0|=1 |A1|=2 |A|=3 old_mins=3 new_mins=2 W_old=3/4 W_new=1/2 ratio=2/3`
   - `A_10 (3,3,4)`: `|A0|=4 |A1|=6 |A|=10 old_mins=10 new_mins=6 W_old=10/27 W_new=2/9 ratio=3/5`
   - `Optimal (3,2,8) 24-list`: `|A0|=16 |A1|=8 |A|=24 old_mins=32 new_mins=16 W_old=32/243 W_new=16/243 ratio=1/2`
   - `Fano-pair (4,2,7) 35-list`: `|A0|=21 |A1|=14 |A|=35 old_mins=35 new_mins=14 W_old=35/256 W_new=7/128 ratio=2/5`
   - `Witt S(4,5,11)-pair (6,2,11)`: `|A0|=330 |A1|=132 |A|=462 old_mins=462 new_mins=132 W_old=77/7776 W_new=11/3888 ratio=2/7`
   - `Matching-cube (2,2,2..10)`: all 5 verified (`ratio=2/3`)
   - `Padded A_10 (L=10, d=s=11..20)`: all 10 verified strictly `< 1 - 1/e = 0.632121`
   - `AG(2,17)`: `N=289, lines=306, bare_pairs=20808, petals=20808, facets=20808, ratio=1/2`
   - `AG(2,31)`: `N=961, lines=992, bare_pairs=184512, petals=276768, facets=276768, ratio=3/5`
   - `PG(2,16)`: `N=273, lines=273, line_size=17`, unique line per pair verified
   - `verify_blowup_bounds.py`:
     - `[A10 L=10] R(3,3,t) = t - (2/5)t^2 < 1-e^(-t) for t in (0.710070, 1]`
     - `[width_four(d=3) L=2580] R(4,3,t) = t - (4/9)t^2 < 1-e^(-t) for t in (0.364221, 0.75]`
     - `[GKLO (6,3) L=O(1)] R(6,3,t) = t - (1/2)t^2 < 1-e^(-t) for ALL t in (0, 0.5]!`
     - `[GKLO (7,3) L=O(1)] coeff = 14/27 > 1/2 (Omega(t^2) strict gap!)`
   - `[SHA-256 PASS] All 8 witness .model files match CERTIFICATES_SHA256.txt.`
4. **Stage `[4/6]` — Planted LRAT corruption negative controls (`src/run_sat_pipeline.py --negative-controls`):**
   - `[NEGATIVE CONTROLS PASSED] All 3 planted LRAT corruptions rejected (dropped empty clause, dropped hint, flipped literal).`
5. **Stage `[5/6]` — Canonical orbit audit & controls (`src/audit_q7_cnc.py`):**
   - `[AUDIT] Verified S4^diag x S3({7,8,9}) partitions all 3^4 = 81 tuples into 4 disjoint orbits: reps=[((7, 8), (7, 8), (7, 8), (7, 8)), ((7, 8), (7, 8), (7, 8), (7, 9)), ((7, 8), (7, 8), (7, 9), (7, 9)), ((7, 8), (7, 8), (7, 9), (8, 9))], orbit_sizes=[3, 24, 18, 36]`
   - Positive control `(4, 2, 7) q = 4` (2 canonical cases):
     - Case 0: `[UNSAT+LRAT] add=24 hints=689`
     - Case 1: `[PASS SAT] |A0|=21 |A1|=14 ratio=2/5`
   - Negative control `(4, 4, 9) q = 6` (4 canonical cases):
     - Case 0 `((6,7),(6,7),(6,7),(6,7))`: `solve=0.30s add=3472 hints=179349 check=0.19s`
     - Case 1 `((6,7),(6,7),(6,7),(6,8))`: `solve=0.89s add=8498 hints=577706 check=0.55s`
     - Case 2 `((6,7),(6,7),(6,8),(6,8))`: `solve=0.77s add=8388 hints=497949 check=0.48s`
     - Case 3 `((6,7),(6,7),(6,8),(7,8))`: `solve=0.61s add=6897 hints=383105 check=0.38s`
6. **Stage `[6/6]` — Small certificate bundle SHA-256 + pure-Python LRAT verification:**
   - `[SHA-256 PASS] All 342 extracted files match CERTIFICATES_SHA256.txt.`
   - `[LRAT PASS] Verified 171/171 extracted .cnf/.lrat pairs (add_steps=77,897, del_steps=0, hints=5,083,973, sum_check=14.94s, wall=2.06s).`
   - `ALL VERIFICATION CHECKS PASSED!`

---

## 2. `(4, 4, 10) q = 7` Cube-and-Conquer Split-Tree Audit (`src/audit_q7_tree.py`)

Executed against the complete 700-leaf `q7_lrat_leaves/` corpus:

- **Standalone audit command:** `python3 src/audit_q7_tree.py <corpus>/q7_lrat_leaves`
  - **Exit code:** `0`
  - **Output:** `[AUDIT PASSED] 700/700 .cnf/.lrat pairs complete and valid in 18.09s! leaves_per_case={0: 104, 1: 184, 2: 127, 3: 285}, internal_splits_UP_verified=261`
- **Manifest export command:** `python3 src/audit_q7_tree.py <corpus>/q7_lrat_leaves --export-manifest certificates/q7_split_tree_manifest.json`
  - **Exit code:** `0`
  - **Output:**
    - `[AUDIT PASSED] 700/700 .cnf/.lrat pairs complete and valid in 96.26s! leaves_per_case={0: 104, 1: 184, 2: 127, 3: 285}, internal_splits_UP_verified=261`
    - `[EXPORTED MANIFEST] certificates/q7_split_tree_manifest.json (261 splits, 700 leaves)`

### Split-Tree Summary (`certificates/q7_split_tree_manifest.json`)

| Case | Orbit | Base vars | Base clauses | Internal UP splits | Leaves |
|---:|---|---:|---:|---:|---:|
| `c0` | `400` | `1,826` | `23,535` | `43` | `104` |
| `c1` | `310` | `1,819` | `23,493` | `68` | `184` |
| `c2` | `220` | `1,826` | `23,535` | `37` | `127` |
| `c3` | `211` | `1,805` | `23,409` | `113` | `285` |
| **Total** | | | | **`261`** | **`700`** |

- Split arity histogram: `30` two-way, `91` three-way, `76` four-way, `64` five-way (`4 + 30*1 + 91*2 + 76*3 + 64*4 = 700` leaves).
- Exact `q = 7` leaf LRAT totals recorded in manifest: `34,453,107` add steps, `2,588` del steps, `20,847,176,825` LRAT bytes, `291,949,887` CNF bytes.

---

## 3. Full Corpus & GitHub Release Archive Integrity

### Uncompressed Corpus Totals (`certificates/CERTIFICATES_SHA256.txt`)

| Extension | File count | Uncompressed bytes | Size (GiB / GB) |
|---|---:|---:|---:|
| `.cnf` | `955` | `523,469,388` | `0.488 GiB` / `0.523 GB` |
| `.lrat` | `940` | `23,886,853,093` | `22.246 GiB` / `23.887 GB` |
| `.model` | `8` | `60,306` | `< 0.001 GiB` |
| **Total** | **`1,903`** | **`24,410,382,787`** | **`22.734 GiB` / `24.410 GB`** |

### GitHub Release `extremizer-complexity-lrat-v1` Archives (`certificates/RELEASE_ARCHIVES_SHA256.txt`)

Verified via `grep -v '^#' certificates/RELEASE_ARCHIVES_SHA256.txt | shasum -a 256 -c -` (**6/6 `OK`**, exit code `0`):

| Archive | Files | Compressed bytes | Compressed MiB | SHA-256 |
|---|---:|---:|---:|---|
| `lrat-corpus-non-q7.tar.zst` | `503` | `638,455,402` | `608.88 MiB` | `d0e54c9d241a4d0f74d5cee39bf0ad5851c217511a394be3757fe932fb7a8bbe` |
| `lrat-corpus-q7-c0.tar.zst` | `208` | `797,637,235` | `760.69 MiB` | `bc79f9a4c2344dafd1ed16417573760960e68740d41979f9ec0b88a89fd84ab8` |
| `lrat-corpus-q7-c1.tar.zst` | `368` | `1,025,207,586` | `977.71 MiB` | `bf603d0ed5d57af80a57f08c2be3da63957f9185ca859d14c521fdfa6d5a7547` |
| `lrat-corpus-q7-c2.tar.zst` | `254` | `769,973,695` | `734.30 MiB` | `13fdc970f576e9a16ac36e13f2c36e72b9489175220363e21d71fd74ce3e3892` |
| `lrat-corpus-q7-c3-part1.tar.zst` | `388` | `821,785,137` | `783.72 MiB` | `19c20a74cd78c9a64493863f28e6a07be79bf03f2b87e4088c5d92c5a055faa5` |
| `lrat-corpus-q7-c3-part2.tar.zst` | `182` | `851,723,308` | `812.27 MiB` | `bf5f68de50ab09441d3c64303884caed442ca611866ea4db8c7f69ceb896703b` |
| **Total** | **`1,903`** | **`4,904,782,363`** | **`4,677.57 MiB` (`4.57 GiB`)** | |

- Git-contained small bundle `certificates/small_certificates.tar.zst`: `342` files (`171` `.cnf` + `171` `.lrat`, every top-level `.lrat <= 2.5 MiB`), `8,725,678` bytes (`8.32 MiB`), SHA-256 `dabcb8c82dfe2bfc0dec8dc806e64c71c12fc656bdb674429d27b405387185df`.

---

## 4. Package Footprint & Privacy Audit

- **Package directory footprint:** `9,836,471` bytes (`9.38 MiB`, `9.5M` on disk), `32` files, zero `__pycache__` or compiled binaries.
- **Privacy & hygiene scan:** Zero violations across all files inside `certificates/extremizer-complexity-lrat/` (zero local paths, zero private repo references, zero internal codenames, zero restricted-notice headers).
