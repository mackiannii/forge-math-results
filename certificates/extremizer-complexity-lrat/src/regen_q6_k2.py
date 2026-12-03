#!/usr/bin/env python3
"""1. Regenerate and LRAT-verify the 7 case_4_4_10_q6_k2_* files on 7 cores with cdcl_lrat2.
2. Solve and LRAT-verify the top-q branch (4, 3, 9) q=6 (3 canonical cases) with cdcl_lrat2 --probe.
"""
import argparse
import concurrent.futures
import os
import subprocess
import sys
import time

SRC_DIR = os.path.dirname(os.path.abspath(__file__))
if SRC_DIR not in sys.path:
    sys.path.insert(0, SRC_DIR)

from audit_q7_cnc import build_canonical_general, canonical_top_cases
from lrat_verify import verify_lrat
from sat_encoder import encode_exact_equality_branch, exact_verify_family

SOLVER2 = os.environ.get("CDCL_LRAT2_BIN", os.path.join(SRC_DIR, "cdcl_lrat2"))
FLAGS = ["--probe", "--luby", "0", "--lbd-keep", "5", "--db-cap", "12000"]


def mask(xs):
    return sum(1 << x for x in xs)


def run_q6_k2_job(item):
    tag, s2, s3, out_dir, solver_bin = item
    cnf, fv, pv, _, _ = encode_exact_equality_branch(4, 4, 10, 6, pin_color1=2)
    cnf.add(pv[(mask([2] + s2), 2)])
    if s3 is not None:
        cnf.add(pv[(mask([3] + s3), 3)])
    cnf.add(-fv[mask([5, 6, 7, 8])], fv[mask([4, 6, 7, 8])])

    cp = os.path.join(out_dir, f"case_{tag}.cnf")
    lp = os.path.join(out_dir, f"case_{tag}.lrat")
    mp = os.path.join(out_dir, f"case_{tag}.model")
    with open(cp, "w") as f:
        f.write(cnf.to_dimacs())
    t0 = time.perf_counter()
    pr = subprocess.run([solver_bin, cp, "--lrat", lp, "--model", mp] + FLAGS, capture_output=True, text=True, timeout=300)
    dt = time.perf_counter() - t0
    assert pr.returncode == 20, f"{tag} rc={pr.returncode}"
    st = verify_lrat(cp, lp)
    return tag, dt, pr.stdout.strip(), st


def run_bonus_439(item):
    idx, base, out_dir, solver_bin = item
    cnf, fv, pv, _, _, hsz = build_canonical_general(4, 3, 9, base)
    tag = f"4_3_9_q6_can{idx}"
    cp = os.path.join(out_dir, f"case_{tag}.cnf")
    lp = os.path.join(out_dir, f"case_{tag}.lrat")
    mp = os.path.join(out_dir, f"case_{tag}.model")
    with open(cp, "w") as f:
        f.write(cnf.to_dimacs())
    t0 = time.perf_counter()
    try:
        pr = subprocess.run([solver_bin, cp, "--lrat", lp, "--model", mp] + FLAGS, capture_output=True, text=True, timeout=90)
    except subprocess.TimeoutExpired:
        for p in (lp, mp):
            if os.path.exists(p):
                os.remove(p)
        return ("TIMEOUT", tag, time.perf_counter() - t0)
    dt = time.perf_counter() - t0
    if pr.returncode == 10:
        if os.path.exists(lp):
            os.remove(lp)
        with open(mp) as mf:
            mod = {abs(int(t)): (int(t) > 0) for t in mf.read().split() if int(t) != 0}
        A0 = [m for m, v in fv.items() if not mod[v]]
        A1 = [P | (1 << (9 + c)) for (P, c), v in pv.items() if mod[v]]
        _, _, Wo, Wn, rat = exact_verify_family(A0, A1, 4, 3, 9)
        return ("SAT", tag, dt, len(A0), len(A1), rat)
    st = verify_lrat(cp, lp)
    return ("UNSAT", tag, dt, st)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description="Regenerate (4,4,10) q=6 k1=2 and (4,3,9) q=6 LRAT certificates.")
    ap.add_argument("--out-dir", default=os.getcwd(), help="Output directory for generated .cnf/.lrat files.")
    ap.add_argument("--solver", default=os.environ.get("CDCL_LRAT2_BIN", SOLVER2), help="Path to compiled cdcl_lrat2 binary.")
    args = ap.parse_args()
    os.makedirs(args.out_dir, exist_ok=True)

    jobs_k2 = []
    for s2n, s2 in [("67", [6, 7]), ("89", [8, 9])]:
        for s3n, s3 in [("67", [6, 7]), ("89", [8, 9]), ("68", [6, 8])]:
            jobs_k2.append((f"4_4_10_q6_k2_s2{s2n}_s3{s3n}", s2, s3, args.out_dir, args.solver))
    jobs_k2.append(("4_4_10_q6_k2_s268", [6, 8], None, args.out_dir, args.solver))

    print(f"Regenerating and verifying {len(jobs_k2)} q6_k2 LRAT files across 7 cores...", flush=True)
    tot_add = tot_del = tot_hints = 0
    tot_solve = tot_check = 0.0
    with concurrent.futures.ProcessPoolExecutor(max_workers=7) as ex:
        for tag, dt, out, st in ex.map(run_q6_k2_job, jobs_k2):
            tot_solve += dt
            tot_add += st["add_steps"]
            tot_del += st["del_steps"]
            tot_hints += st["total_hints"]
            tot_check += st["check_sec"]
            print(
                f"[UNSAT+LRAT {tag}] solve={dt:.2f}s | add={st['add_steps']} del={st['del_steps']} "
                f"hints={st['total_hints']} check={st['check_sec']:.2f}s",
                flush=True,
            )
    print(
        f"q6_k2 ALL 7 VERIFIED! solve={tot_solve:.2f}s add={tot_add} del={tot_del} "
        f"hints={tot_hints} check={tot_check:.2f}s",
        flush=True,
    )

    reps439 = canonical_top_cases(4, 3, 9)
    print(f"Checking (4,3,9) q=6 ({len(reps439)} canonical cases, 90s cap)...", flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=3) as ex:
        for res in ex.map(run_bonus_439, [(i, b, args.out_dir, args.solver) for i, b in enumerate(reps439)]):
            print("  ", res, flush=True)
