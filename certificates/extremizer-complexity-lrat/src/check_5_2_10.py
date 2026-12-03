#!/usr/bin/env python3
"""Check remaining branches q=5 (k1=1,2,3 with S3({2,3,4}) lex break) and q=6 (2 canonical cases)
of (5, 2, 10) with cdcl_lrat2 --probe (configurable timeout; default 90s).
"""
import argparse
import concurrent.futures
import os
import subprocess
import sys
import time
from fractions import Fraction
from itertools import combinations

SRC_DIR = os.path.dirname(os.path.abspath(__file__))
if SRC_DIR not in sys.path:
    sys.path.insert(0, SRC_DIR)

from audit_q7_cnc import (
    add_lex_leader,
    apply_perm_general,
    build_canonical_general,
    canonical_top_cases,
)
from lrat_verify import verify_lrat
from sat_encoder import encode_exact_equality_branch, exact_verify_family

SOLVER2 = os.environ.get("CDCL_LRAT2_BIN", os.path.join(SRC_DIR, "cdcl_lrat2"))
FLAGS = ["--probe", "--luby", "0", "--lbd-keep", "5", "--db-cap", "12000"]


def mask(xs):
    return sum(1 << x for x in xs)


def run_job(item):
    kind = item[0]
    if kind == "q6":
        _, idx, base, out_dir, solver_bin, timeout_s = item
        cnf, fv, pv, _, _, _ = build_canonical_general(5, 2, 10, base)
        tag = f"5_2_10_q6_can{idx}"
    else:
        _, k1, out_dir, solver_bin, timeout_s = item
        cnf, fv, pv, _, _ = encode_exact_equality_branch(5, 2, 10, 5, pin_color1=k1)
        core = [0, 1, 5, 6, 7, 8, 9]

        def np_vars(x):
            out = []
            for comb in sorted(combinations(core, 4), key=lambda c: (-sum(1 for u in c if u >= 5), c)):
                out.append(fv[mask(list(comb) + [x])])
            for comb in sorted(combinations(core, 3), key=lambda c: (-sum(1 for u in c if u >= 5), c)):
                P = mask(list(comb) + [x])
                for c in range(2):
                    out.append(pv[(P, c)])
            return out

        V_np = np_vars(2) + np_vars(3) + np_vars(4)
        for a, b in [(2, 3), (3, 4)]:
            pE = list(range(10))
            pE[a], pE[b] = pE[b], pE[a]
            vmap = apply_perm_general(10, pE, [0, 1], fv, pv)
            add_lex_leader(cnf, V_np, vmap, max_bits=8)
        tag = f"5_2_10_q5_k{k1}"

    cp = os.path.join(out_dir, f"case_{tag}.cnf")
    lp = os.path.join(out_dir, f"case_{tag}.lrat")
    mp = os.path.join(out_dir, f"case_{tag}.model")
    with open(cp, "w") as f:
        f.write(cnf.to_dimacs())
    t0 = time.perf_counter()
    try:
        pr = subprocess.run([solver_bin, cp, "--lrat", lp, "--model", mp] + FLAGS, capture_output=True, text=True, timeout=timeout_s)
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
        A1 = [P | (1 << (10 + c)) for (P, c), v in pv.items() if mod[v]]
        _, _, Wo, Wn, rat = exact_verify_family(A0, A1, 5, 2, 10)
        assert rat == Fraction(2, 6)
        return ("SAT", tag, dt, len(A0), len(A1), rat)
    st = verify_lrat(cp, lp)
    return ("UNSAT", tag, dt, st)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description="Check remaining q=5,6 branches of (5,2,10).")
    ap.add_argument("--out-dir", default=os.getcwd(), help="Output directory for generated .cnf/.lrat files.")
    ap.add_argument("--solver", default=os.environ.get("CDCL_LRAT2_BIN", SOLVER2), help="Path to compiled cdcl_lrat2 binary.")
    ap.add_argument("--timeout", type=int, default=90, help="Per-branch timeout in seconds (default: 90).")
    args = ap.parse_args()
    os.makedirs(args.out_dir, exist_ok=True)

    reps6 = canonical_top_cases(5, 2, 10)
    jobs = [("q5", k1, args.out_dir, args.solver, args.timeout) for k1 in (1, 2, 3)] + [
        ("q6", i, b, args.out_dir, args.solver, args.timeout) for i, b in enumerate(reps6)
    ]
    print(f"Checking {len(jobs)} remaining (5, 2, 10) branches across 5 cores ({args.timeout}s cap)...", flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=5) as ex:
        for res in ex.map(run_job, jobs):
            print(" ", res, flush=True)
