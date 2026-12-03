#!/usr/bin/env python3
"""Independent completeness audit of the 700 LRAT leaves for (4, 4, 10) q = 7.

Without trusting the solver's split heuristics or logs, reads ONLY the 700
leaf .cnf/.lrat pairs on disk, checks that:
  1. Every leaf .cnf starts identically with the exact canonical base CNF c0..c3
     and adds only its cube unit literals.
  2. Every internal split node N with children adding literals L_1, ..., L_k
     satisfies: (base_cnf /\\ cube(N) /\\ ~L_1 /\\ ... /\\ ~L_k) derives a
     contradiction by pure unit propagation alone!
     (Equivalently, cube(N) |- L_1 \\/ ... \\/ L_k modulo base_cnf.)
  3. Every leaf has a corresponding .lrat ending in the empty clause (` 0 `).

Optional flags:
  --export-manifest <path.json>  Export complete JSON split-tree & leaf manifest
                                 (including SHA-256 digests, sizes, clause/line counts).
  --verify-lrat                  Also run pure-Python lrat_verify.py on all 700 leaves.
  --workers <N>                  Parallel workers for --verify-lrat (default: 4).
"""
import argparse
import concurrent.futures
import glob
import hashlib
import json
import os
import sys
import time

SRC_DIR = os.path.dirname(os.path.abspath(__file__))
if SRC_DIR not in sys.path:
    sys.path.insert(0, SRC_DIR)

from audit_q7_cnc import build_canonical_general, canonical_top_cases
from lrat_verify import verify_lrat
from solve_4_4_10_q7_multiway import propagate_cube


def parse_cnf_clauses(path: str):
    clauses = []
    nvars = 0
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("c"):
                continue
            if line.startswith("p "):
                nvars = int(line.split()[2])
                continue
            lits = [int(x) for x in line.split()[:-1]]
            clauses.append(lits)
    return nvars, clauses


def sha256_and_line_counts(path: str, is_lrat: bool = False):
    h = hashlib.sha256()
    size = 0
    add_lines = 0
    del_lines = 0
    with open(path, "rb") as f:
        if not is_lrat:
            while True:
                chunk = f.read(1 << 20)
                if not chunk:
                    break
                h.update(chunk)
                size += len(chunk)
        else:
            for line in f:
                h.update(line)
                size += len(line)
                s = line.lstrip()
                if not s or s.startswith(b"c"):
                    continue
                parts = s.split(None, 2)
                if len(parts) >= 2 and parts[1] == b"d":
                    del_lines += 1
                else:
                    add_lines += 1
    return h.hexdigest(), size, add_lines, del_lines


def _verify_pair(pair):
    cp, lp = pair
    return os.path.basename(lp), verify_lrat(cp, lp)


def main():
    ap = argparse.ArgumentParser(description="Audit completeness of the 700-leaf (4,4,10) q=7 CnC proof tree.")
    ap.add_argument(
        "leaves_dir",
        nargs="?",
        default=os.path.join(os.getcwd(), "q7_lrat_leaves"),
        help="Directory containing the 700 c{0..3}_r*.cnf and .lrat files (default: ./q7_lrat_leaves).",
    )
    ap.add_argument("--export-manifest", default=None, help="Optional JSON file path to export full split-tree manifest.")
    ap.add_argument("--verify-lrat", action="store_true", help="Also verify every leaf with pure-Python lrat_verify.py.")
    ap.add_argument("--workers", type=int, default=4, help="Parallel worker count for --verify-lrat (default: 4).")
    args = ap.parse_args()

    out_dir = args.leaves_dir
    t0 = time.perf_counter()
    reps = canonical_top_cases(4, 4, 10)
    orbit_labels = ["400", "310", "220", "211"]
    base_data = {}
    base_meta = {}
    for idx, base in enumerate(reps):
        cnf, _, _, _, _, hsz = build_canonical_general(4, 4, 10, base)
        base_data[idx] = (cnf.num_vars, cnf.clauses)
        base_meta[idx] = {
            "case_index": idx,
            "orbit_type": orbit_labels[idx],
            "base_petals_Bstar": [list(t) for t in base],
            "stabilizer_H_order": hsz,
            "full_stabilizer_order": 6 * hsz,
            "base_num_vars": cnf.num_vars,
            "base_num_clauses": len(cnf.clauses),
        }

    cnf_files = sorted(glob.glob(os.path.join(out_dir, "*.cnf")))
    lrat_files = sorted(glob.glob(os.path.join(out_dir, "*.lrat")))
    assert len(cnf_files) == len(lrat_files) == 700, (len(cnf_files), len(lrat_files))

    trees = {i: {} for i in range(4)}
    leaf_records = []
    for cp in cnf_files:
        stem = os.path.basename(cp)[:-4]
        lp = cp[:-4] + ".lrat"
        assert os.path.exists(lp), f"Missing {lp}"
        with open(lp, "rb") as f:
            f.seek(max(0, os.path.getsize(lp) - 16384))
            tail = f.read().decode("utf-8", errors="ignore").strip().splitlines()
        assert tail and tail[-1].split()[1] == "0", f"{lp} tail does not end in empty clause: {tail[-1:]}"

        parts = stem.split("_")
        cidx = int(parts[0][1:])
        assert parts[1] == "r"
        steps = tuple(parts[2:])
        nv, cl = parse_cnf_clauses(cp)
        bnv, bcl = base_data[cidx]
        assert nv == bnv and cl[: len(bcl)] == bcl, f"Base CNF mismatch in {stem}"
        extra = cl[len(bcl) :]
        assert len(extra) == len(steps) and all(len(u) == 1 for u in extra), f"Unexpected extra clauses in {stem}"
        cube = [u[0] for u in extra]
        trees[cidx][steps] = cube

        if args.export_manifest:
            cnf_sha, cnf_sz, _, _ = sha256_and_line_counts(cp, is_lrat=False)
            lrat_sha, lrat_sz, add_steps, del_steps = sha256_and_line_counts(lp, is_lrat=True)
            leaf_records.append(
                {
                    "stem": stem,
                    "case_index": cidx,
                    "path_steps": list(steps),
                    "cube_literals": cube,
                    "cnf_file": f"q7_lrat_leaves/{stem}.cnf",
                    "cnf_bytes": cnf_sz,
                    "cnf_clauses": len(cl),
                    "cnf_sha256": cnf_sha,
                    "lrat_file": f"q7_lrat_leaves/{stem}.lrat",
                    "lrat_bytes": lrat_sz,
                    "lrat_add_steps": add_steps,
                    "lrat_del_steps": del_steps,
                    "lrat_sha256": lrat_sha,
                }
            )

    total_splits = 0
    split_records = []
    for cidx in range(4):
        leaves = trees[cidx]
        bnv, bcl = base_data[cidx]
        children_of = {}
        node_cube = {(): []}
        for steps, cube in leaves.items():
            for d in range(len(steps)):
                par = steps[:d]
                ch = steps[: d + 1]
                node_cube.setdefault(par, cube[:d])
                assert node_cube[par] == cube[:d]
                children_of.setdefault(par, {})[ch] = cube[d]

        assert () in leaves or () in children_of
        for par in sorted(children_of.keys(), key=lambda p: (len(p), p)):
            ch_dict = children_of[par]
            assert par not in leaves, f"Node {cidx}:{par} is both leaf and internal!"
            sorted_ch = sorted(ch_dict.items())
            lits = [lit for _, lit in sorted_ch]
            neg_all = node_cube[par] + [-l for l in lits]
            res = propagate_cube(bnv, bcl, neg_all)
            assert res is None, f"INCOMPLETE SPLIT at case {cidx} {par}: lits={lits} did NOT UP-contradict!"
            total_splits += 1
            if args.export_manifest:
                split_records.append(
                    {
                        "case_index": cidx,
                        "node_path": list(par),
                        "node_cube_literals": node_cube[par],
                        "children": [{"step": ch[-1], "literal": lit} for ch, lit in sorted_ch],
                        "arity": len(sorted_ch),
                        "up_contradiction_verified": True,
                    }
                )

    dt = time.perf_counter() - t0
    per_case = {c: len(trees[c]) for c in range(4)}
    print(
        f"[AUDIT PASSED] 700/700 .cnf/.lrat pairs complete and valid in {dt:.2f}s! "
        f"leaves_per_case={per_case}, internal_splits_UP_verified={total_splits}",
        flush=True,
    )

    if args.export_manifest:
        for idx in range(4):
            base_meta[idx]["leaf_count"] = per_case[idx]
            base_meta[idx]["internal_split_count"] = sum(1 for r in split_records if r["case_index"] == idx)
        manifest = {
            "problem": "(4, 4, 10) top-boundary q = 7 canonical Cube-and-Conquer LRAT proof tree",
            "total_canonical_orbits": 4,
            "total_internal_splits": total_splits,
            "total_leaves": len(leaf_records),
            "total_lrat_bytes": sum(r["lrat_bytes"] for r in leaf_records),
            "total_cnf_bytes": sum(r["cnf_bytes"] for r in leaf_records),
            "total_lrat_add_steps": sum(r["lrat_add_steps"] for r in leaf_records),
            "total_lrat_del_steps": sum(r["lrat_del_steps"] for r in leaf_records),
            "canonical_orbits": [base_meta[i] for i in range(4)],
            "internal_splits": split_records,
            "leaves": leaf_records,
        }
        with open(args.export_manifest, "w") as mf:
            json.dump(manifest, mf, indent=2)
            mf.write("\n")
        print(f"[EXPORTED MANIFEST] {args.export_manifest} ({len(split_records)} splits, {len(leaf_records)} leaves)", flush=True)

    if args.verify_lrat:
        t_v0 = time.perf_counter()
        pairs = [(cp, cp[:-4] + ".lrat") for cp in cnf_files]
        tot_add = tot_del = tot_hints = 0
        tot_check = 0.0
        with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
            for done_i, (name, st) in enumerate(ex.map(_verify_pair, pairs), 1):
                tot_add += st["add_steps"]
                tot_del += st["del_steps"]
                tot_hints += st["total_hints"]
                tot_check += st["check_sec"]
                if done_i % 50 == 0 or done_i == len(pairs):
                    print(
                        f"  [LRAT {done_i}/{len(pairs)}] cum_add={tot_add} cum_del={tot_del} "
                        f"cum_hints={tot_hints} wall={time.perf_counter()-t_v0:.1f}s",
                        flush=True,
                    )
        print(
            f"[ALL 700 q=7 LEAVES LRAT VERIFIED] add={tot_add} del={tot_del} "
            f"hints={tot_hints} sum_check={tot_check:.2f}s wall={time.perf_counter()-t_v0:.2f}s",
            flush=True,
        )


if __name__ == "__main__":
    main()
