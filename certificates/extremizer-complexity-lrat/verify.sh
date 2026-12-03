#!/usr/bin/env bash
# End-to-end independent verification script for the SAT/LRAT Extremizer Complexity Corpus.
#
# Dependencies: python3, c++ (C++17), zstd, tar
#
# Usage:
#   bash verify.sh                                   # Standard verification (git-contained bundle)
#   bash verify.sh --full-corpus /path/to/extracted  # Standard + full 1,903-file release corpus
#   bash verify.sh --workers 8                       # Set parallel verification worker count
set -euo pipefail

export PYTHONDONTWRITEBYTECODE=1

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
FULL_CORPUS=""
WORKERS=""

while [[ $# -gt 0 ]]; do
  case "$1" in
    --full-corpus)
      FULL_CORPUS="$2"
      shift 2
      ;;
    --workers)
      WORKERS="$2"
      shift 2
      ;;
    -h|--help)
      echo "Usage: bash verify.sh [--full-corpus <extracted-release-dir>] [--workers <N>]"
      exit 0
      ;;
    *)
      echo "Unknown option: $1" >&2
      exit 2
      ;;
  esac
done

if [[ -z "$WORKERS" ]]; then
  WORKERS="$(python3 -c 'import os; print(max(1, min(8, os.cpu_count() or 4)))')"
fi

ZSTD_BIN="$(command -v zstd || true)"
if [[ -z "$ZSTD_BIN" && -x /opt/homebrew/bin/zstd ]]; then
  ZSTD_BIN="/opt/homebrew/bin/zstd"
fi
if [[ -z "$ZSTD_BIN" ]]; then
  echo "ERROR: zstd binary not found in PATH." >&2
  exit 1
fi

for cmd in python3 c++ tar; do
  if ! command -v "$cmd" >/dev/null 2>&1; then
    echo "ERROR: required command '$cmd' not found in PATH." >&2
    exit 1
  fi
done

TMP_DIR="$(mktemp -d -t extremizer_lrat_verify.XXXXXX)"
trap 'rm -rf "$TMP_DIR"' EXIT

cat > "$TMP_DIR/verify_lrat_batch.py" <<'PY'
import concurrent.futures
import pathlib
import sys
import time

src_dir = sys.argv[1]
root = pathlib.Path(sys.argv[2])
workers = int(sys.argv[3])
mode = sys.argv[4]

if src_dir not in sys.path:
    sys.path.insert(0, src_dir)
from lrat_verify import verify_lrat


def check_one(args):
    cp, lp, rel = args
    return rel, verify_lrat(cp, lp)


if __name__ == "__main__":
    lrat_files = sorted(root.rglob("*.lrat"))
    if mode == "full":
        assert len(lrat_files) == 940, f"Expected 940 .lrat files, found {len(lrat_files)}"
    else:
        assert len(lrat_files) > 0, "No .lrat files found"
    jobs = [(str(lp.with_suffix(".cnf")), str(lp), lp.relative_to(root).as_posix()) for lp in lrat_files]

    t0 = time.perf_counter()
    tot_add = tot_del = tot_hints = 0
    tot_check = 0.0
    q4410_cnt = q4410_add = q4410_del = q4410_hints = 0
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
        for idx, (rel, st) in enumerate(ex.map(check_one, jobs), 1):
            tot_add += st["add_steps"]
            tot_del += st["del_steps"]
            tot_hints += st["total_hints"]
            tot_check += st["check_sec"]
            if rel.startswith("case_4_4_10_") or rel.startswith("q7_lrat_leaves/"):
                q4410_cnt += 1
                q4410_add += st["add_steps"]
                q4410_del += st["del_steps"]
                q4410_hints += st["total_hints"]
            if mode == "full" and (idx % 100 == 0 or idx == len(jobs)):
                print(
                    f"  [FULL LRAT {idx}/{len(jobs)}] cum_add={tot_add:,} cum_hints={tot_hints:,} wall={time.perf_counter()-t0:.1f}s",
                    flush=True,
                )
    wall = time.perf_counter() - t0
    if mode == "full":
        print(
            f"[FULL-CORPUS LRAT PASS] Verified {len(jobs)}/940 LRAT proofs "
            f"(add_steps={tot_add:,}, del_steps={tot_del:,}, hints={tot_hints:,}, "
            f"sum_check={tot_check:.2f}s, wall={wall:.2f}s)."
        )
        print(
            f"  [(4,4,10) SUBSET] {q4410_cnt}/751 proofs: "
            f"add_steps={q4410_add:,}, del_steps={q4410_del:,}, hints={q4410_hints:,}."
        )
    else:
        print(
            f"[LRAT PASS] Verified {len(jobs)}/{len(jobs)} extracted .cnf/.lrat pairs "
            f"(add_steps={tot_add:,}, del_steps={tot_del:,}, hints={tot_hints:,}, "
            f"sum_check={tot_check:.2f}s, wall={wall:.2f}s)."
        )
PY

echo "========================================================================"
echo "SAT/LRAT Extremizer Complexity Verification"
echo "Package dir : $SCRIPT_DIR"
echo "Workers     : $WORKERS"
echo "========================================================================"

echo ""
echo "[1/6] Compiling src/cdcl_lrat2.cpp into temporary build directory..."
c++ -O3 -std=c++17 "$SCRIPT_DIR/src/cdcl_lrat2.cpp" -o "$TMP_DIR/cdcl_lrat2"
export CDCL_LRAT2_BIN="$TMP_DIR/cdcl_lrat2"
echo "  Compiled $CDCL_LRAT2_BIN cleanly."

echo ""
echo "[2/6] Running 1-to-1 brute-force SAT encoding equivalence validation..."
python3 "$SCRIPT_DIR/src/validate_encoding.py"
python3 "$SCRIPT_DIR/src/q_top_compact.py"

echo ""
echo "[3/6] Verifying exact rational witnesses, elementary families, and L=O(1) bounds..."
python3 "$SCRIPT_DIR/src/verify_all_constructions.py"
python3 "$SCRIPT_DIR/src/check_elementary_families.py"
python3 "$SCRIPT_DIR/src/verify_blowup_bounds.py"

python3 - "$SCRIPT_DIR/witnesses" "$SCRIPT_DIR/certificates/CERTIFICATES_SHA256.txt" <<'PY'
import hashlib, pathlib, sys
wit_dir = pathlib.Path(sys.argv[1])
manifest = {}
for line in open(sys.argv[2]):
    line = line.strip()
    if not line or line.startswith("#"):
        continue
    sha, rel = line.split(None, 1)
    manifest[rel] = sha
models = sorted(wit_dir.glob("*.model"))
assert len(models) == 8, f"Expected 8 witness models, found {len(models)}"
for m in models:
    got = hashlib.sha256(m.read_bytes()).hexdigest()
    exp = manifest[m.name]
    assert got == exp, f"SHA-256 mismatch for witness {m.name}: {got} != {exp}"
print(f"[SHA-256 PASS] All {len(models)} witness .model files match CERTIFICATES_SHA256.txt.")
PY

echo ""
echo "[4/6] Running 3 planted LRAT corruption negative controls..."
SMALL_DIR="$TMP_DIR/small_certs"
mkdir -p "$SMALL_DIR"
"$ZSTD_BIN" -dc "$SCRIPT_DIR/certificates/small_certificates.tar.zst" | tar -xf - -C "$SMALL_DIR"
python3 "$SCRIPT_DIR/src/run_sat_pipeline.py" --negative-controls \
  "$SMALL_DIR/case_3_2_4.cnf" "$SMALL_DIR/case_3_2_4.lrat"

echo ""
echo "[5/6] Auditing 81->4 canonical orbit reduction, (4,2,7) SAT positive control, and (4,4,9) q=6 UNSAT negative control..."
python3 "$SCRIPT_DIR/src/audit_q7_cnc.py"

echo ""
echo "[6/6] Checking SHA-256 and independently verifying all extracted small LRAT certificates..."
python3 - "$SMALL_DIR" "$SCRIPT_DIR/certificates/CERTIFICATES_SHA256.txt" <<'PY'
import hashlib, pathlib, sys
small_dir, manifest_path = pathlib.Path(sys.argv[1]), sys.argv[2]
manifest = {}
for line in open(manifest_path):
    line = line.strip()
    if not line or line.startswith("#"):
        continue
    sha, rel = line.split(None, 1)
    manifest[rel] = sha

extracted = sorted(p for p in small_dir.rglob("*") if p.is_file())
assert extracted, "No files extracted from small_certificates.tar.zst"
for p in extracted:
    rel = p.relative_to(small_dir).as_posix()
    assert rel in manifest, f"Unexpected file not in CERTIFICATES_SHA256.txt: {rel}"
    h = hashlib.sha256()
    with open(p, "rb") as f:
        while True:
            b = f.read(1 << 20)
            if not b:
                break
            h.update(b)
    assert h.hexdigest() == manifest[rel], f"SHA-256 mismatch on {rel}"
print(f"[SHA-256 PASS] All {len(extracted)} extracted files match CERTIFICATES_SHA256.txt.")
PY

python3 "$TMP_DIR/verify_lrat_batch.py" "$SCRIPT_DIR/src" "$SMALL_DIR" "$WORKERS" small

if [[ -n "$FULL_CORPUS" ]]; then
  echo ""
  echo "========================================================================"
  echo "[FULL-CORPUS MODE] Auditing extracted release corpus: $FULL_CORPUS"
  echo "========================================================================"
  python3 - "$FULL_CORPUS" "$SCRIPT_DIR/certificates/CERTIFICATES_SHA256.txt" "$WORKERS" <<'PY'
import concurrent.futures, hashlib, pathlib, sys, time
root = pathlib.Path(sys.argv[1])
manifest_path = sys.argv[2]
workers = int(sys.argv[3])
entries = []
for line in open(manifest_path):
    line = line.strip()
    if not line or line.startswith("#"):
        continue
    sha, rel = line.split(None, 1)
    entries.append((sha, rel))

def check_sha(item):
    exp, rel = item
    p = root / rel
    if not p.is_file():
        return (rel, "MISSING")
    h = hashlib.sha256()
    with open(p, "rb") as f:
        while True:
            b = f.read(1 << 20)
            if not b:
                break
            h.update(b)
    got = h.hexdigest()
    return (rel, "OK" if got == exp else f"MISMATCH {got} != {exp}")

t0 = time.perf_counter()
with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as ex:
    results = list(ex.map(check_sha, entries))
bad = [r for r in results if r[1] != "OK"]
assert not bad, f"Full-corpus SHA-256 failures ({len(bad)}): {bad[:5]}"
print(f"[FULL-CORPUS SHA-256 PASS] All {len(entries)}/1903 corpus files match CERTIFICATES_SHA256.txt in {time.perf_counter()-t0:.2f}s.")
PY

  echo ""
  echo "[FULL-CORPUS] Running audit_q7_tree.py on 700 (4,4,10) q=7 leaves..."
  python3 "$SCRIPT_DIR/src/audit_q7_tree.py" "$FULL_CORPUS/q7_lrat_leaves"

  echo ""
  echo "[FULL-CORPUS] Verifying ALL 940 LRAT certificates (including all 751 (4,4,10) proofs) with pure-Python lrat_verify.py..."
  python3 "$TMP_DIR/verify_lrat_batch.py" "$SCRIPT_DIR/src" "$FULL_CORPUS" "$WORKERS" full
fi

echo ""
echo "ALL VERIFICATION CHECKS PASSED!"
