#!/usr/bin/env python3
"""100%-sound Canonical 4-Branch + Adaptive Multi-Way Pivot Cube-and-Conquer LRAT Solver
for (4, 4, 10) q = 7 (the top-rank boundary case of N(4, 4) >= 11).

Architecture:
1. Uses audit_q7_cnc.build_canonical_general(4, 4, 10, base) for the 4 disjoint
   canonical orbit representatives covering all 3^4 = 81 tuples (S0, S1, S2, S3):
     - c0 (400): ((7,8),(7,8),(7,8),(7,8))
     - c1 (310): ((7,8),(7,8),(7,8),(7,9))
     - c2 (220): ((7,8),(7,8),(7,9),(7,9))
     - c3 (211): ((7,8),(7,8),(7,9),(8,9))
   with audited Crawford lex-leader constraints on H and S3({4,5,6}).
2. On timeout of any node, uses exact unit propagation to pick the tightest
   multi-way exactly_one pivot partition hit[(B | {x}, c)] for a forced avoid[B]
   (100% sound exhaustive disjunction over all non-falsified x in E \\ B),
   falling back to binary lookahead only if no multi-way pivot split exists.
3. Solves every leaf with cdcl_lrat2 (--probe --luby 0 --lbd-keep 5 --db-cap 12000)
   and verifies every LRAT proof independently with lrat_verify.py (or exact_verify_family if SAT).
"""
import argparse
import concurrent.futures
import os
import shutil
import subprocess
import sys
import time
from collections import deque
from fractions import Fraction

SRC_DIR = os.path.dirname(os.path.abspath(__file__))
if SRC_DIR not in sys.path:
    sys.path.insert(0, SRC_DIR)

from audit_q7_cnc import build_canonical_general, canonical_top_cases
from lrat_verify import verify_lrat
from sat_encoder import exact_verify_family

SOLVER2 = os.environ.get("CDCL_LRAT2_BIN", os.path.join(SRC_DIR, "cdcl_lrat2"))
SOLVER_FLAGS = ["--probe", "--luby", "0", "--lbd-keep", "5", "--db-cap", "12000"]


def propagate_cube(num_vars: int, clauses: list[list[int]], cube: list[int]):
    assign = {}
    for l in cube:
        v = abs(l)
        s = l > 0
        if v in assign:
            if assign[v] != s:
                return None
        else:
            assign[v] = s
    changed = True
    while changed:
        changed = False
        for cl in clauses:
            un = 0
            ul = 0
            sat = False
            for lit in cl:
                v = abs(lit)
                if v in assign:
                    if (lit > 0) == assign[v]:
                        sat = True
                        break
                else:
                    un += 1
                    ul = lit
                    if un > 1:
                        break
            if sat:
                continue
            if un == 0:
                return None
            if un == 1:
                assign[abs(ul)] = ul > 0
                changed = True
    return assign


def choose_split(cnf, fv, av, hit, cube):
    """Pick an exhaustive partition of `cube`:
    Prefer a multi-way exactly_one pivot split (av[B]==True -> OR_{x in surv} hit[B+x, c]).
    Returns (description, list of (child_tag_suffix, extra_lits, child_prop_size)).
    """
    base = propagate_cube(cnf.num_vars, cnf.clauses, cube)
    if base is None:
        used = {abs(l) for l in cube}
        v = next(i for i in range(1, cnf.num_vars + 1) if i not in used)
        return "bin(base_UP)", [("n", [-v], 0), ("p", [v], 0)]

    cands = []
    for B, abv in av.items():
        if base.get(abv) is not True:
            continue
        outside = [x for x in range(10) if not ((B >> x) & 1)]
        for c in range(4):
            if any(base.get(hit[(B | (1 << x), c)]) is True for x in outside):
                continue
            surv = [x for x in outside if base.get(hit[(B | (1 << x), c)]) is not False]
            if len(surv) >= 2:
                overlap789 = (B >> 7 & 1) + (B >> 8 & 1) + (B >> 9 & 1)
                cands.append((len(surv), -overlap789, c, B, surv))

    if cands:
        cands.sort()
        best_score = None
        best_children = None
        best_desc = ""
        for _, _, c, B, surv in cands[:14]:
            children = []
            live = 0
            min_prop = 10**9
            tot_prop = 0
            for x in surv:
                lit = hit[(B | (1 << x), c)]
                sub = propagate_cube(cnf.num_vars, cnf.clauses, cube + [lit])
                if sub is None:
                    children.append((f"x{x}", [lit], 10**9))
                else:
                    live += 1
                    ps = len(sub)
                    min_prop = min(min_prop, ps)
                    tot_prop += ps
                    children.append((f"x{x}", [lit], ps))
            if live == 0:
                min_prop = 10**9
            score = (1 if live <= 1 else 0, min_prop - 25 * live, -live, tot_prop)
            if best_score is None or score > best_score:
                best_score = score
                best_children = children
                bstr = "".join(str(i) for i in range(10) if (B >> i) & 1)
                best_desc = f"pivot(B={bstr},c={c},surv={len(surv)},live={live},min_p={min_prop})"
        best_children.sort(key=lambda t: -t[2])
        return best_desc, best_children

    prio = list(av.values()) + list(fv.values()) + list(hit.values())
    unassigned = [v for v in dict.fromkeys(prio) if v not in base]
    if not unassigned:
        unassigned = [v for v in range(1, cnf.num_vars + 1) if v not in base]
    best_v = unassigned[0]
    best_sc = (-1, -1)
    for v in unassigned[:100]:
        aT = propagate_cube(cnf.num_vars, cnf.clauses, cube + [v])
        if aT is None:
            return f"bin(v={v},UP_T)", [("p", [v], 10**9), ("n", [-v], 0)]
        aF = propagate_cube(cnf.num_vars, cnf.clauses, cube + [-v])
        if aF is None:
            return f"bin(v={v},UP_F)", [("n", [-v], 10**9), ("p", [v], 0)]
        sc = (min(len(aT), len(aF)), len(aT) + len(aF))
        if sc > best_sc:
            best_sc = sc
            best_v = v
    return f"bin(v={best_v})", [("p", [best_v], 1), ("n", [-best_v], 0)]


def solve_node(args):
    case_idx, base, leaf_id, cube, timeout_s, out_dir, solver_bin = args
    cnf, fv, pv, av, hit, _ = build_canonical_general(4, 4, 10, base)
    for lit in cube:
        cnf.add(lit)
    tag = f"c{case_idx}_{leaf_id}"
    cnf_path = os.path.join(out_dir, f"{tag}.cnf")
    lrat_path = os.path.join(out_dir, f"{tag}.lrat")
    mod_path = os.path.join(out_dir, f"{tag}.mod")
    with open(cnf_path, "w") as f:
        f.write(cnf.to_dimacs())

    t0 = time.perf_counter()
    try:
        pr = subprocess.run(
            [solver_bin, cnf_path, "--lrat", lrat_path, "--model", mod_path] + SOLVER_FLAGS,
            capture_output=True,
            text=True,
            timeout=timeout_s,
        )
    except subprocess.TimeoutExpired:
        for p in (lrat_path, mod_path):
            if os.path.exists(p):
                os.remove(p)
        desc, children = choose_split(cnf, fv, av, hit, cube)
        if os.path.exists(cnf_path):
            os.remove(cnf_path)
        return ("SPLIT", case_idx, base, leaf_id, cube, desc, children, time.perf_counter() - t0)

    dt = time.perf_counter() - t0
    if pr.returncode == 10:
        if os.path.exists(lrat_path):
            os.remove(lrat_path)
        with open(mod_path) as mf:
            mod = {abs(int(t)): (int(t) > 0) for t in mf.read().split() if int(t) != 0}
        A0 = [m for m, v in fv.items() if not mod[v]]
        A1 = [P | (1 << (10 + c)) for (P, c), v in pv.items() if mod[v]]
        _, _, Wo, Wn, rat = exact_verify_family(A0, A1, 4, 4, 10)
        assert rat == Fraction(4, 7)
        return ("SAT", tag, dt, len(A0), len(A1), Wo, Wn, rat, A0, A1)
    elif pr.returncode == 20:
        stats = verify_lrat(cnf_path, lrat_path)
        return ("UNSAT", tag, dt, stats, pr.stdout.strip())
    else:
        raise RuntimeError(f"{tag} rc={pr.returncode} err={pr.stderr}")


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description="Canonical 4-branch multi-way pivot CnC LRAT solver for (4,4,10) q=7.")
    ap.add_argument("--out-dir", default=os.path.join(os.getcwd(), "q7_lrat_leaves"), help="Output directory for leaf .cnf/.lrat files.")
    ap.add_argument("--workers", type=int, default=8, help="Parallel worker count (default: 8).")
    ap.add_argument("--solver", default=os.environ.get("CDCL_LRAT2_BIN", SOLVER2), help="Path to compiled cdcl_lrat2 binary.")
    args = ap.parse_args()

    out_dir = args.out_dir
    if os.path.exists(out_dir):
        shutil.rmtree(out_dir)
    os.makedirs(out_dir, exist_ok=True)

    reps = canonical_top_cases(4, 4, 10)
    assert len(reps) == 4
    pending = deque()
    for idx, base in enumerate(reps):
        pending.append((idx, base, "r", [], 15, out_dir, args.solver))

    tot_add = tot_del = tot_hints = 0
    tot_solve = tot_check = 0.0
    leaves = 0
    t_wall0 = time.perf_counter()

    print(f"Launching 4-branch Canonical Multi-Way Pivot CnC for (4,4,10) q=7 across {args.workers} cores...", flush=True)
    with concurrent.futures.ProcessPoolExecutor(max_workers=args.workers) as ex:
        in_flight = set()
        while pending or in_flight:
            while pending and len(in_flight) < args.workers:
                job = pending.popleft()
                in_flight.add(ex.submit(solve_node, job))
            done, in_flight = concurrent.futures.wait(in_flight, return_when=concurrent.futures.FIRST_COMPLETED)
            for fut in done:
                res = fut.result()
                if res[0] == "SAT":
                    _, tag, dt, n0, n1, Wo, Wn, rat, A0, A1 = res
                    print(f"*** [SAT {tag}] {dt:.2f}s |A0|={n0} |A1|={n1} W_old={Wo} W_new={Wn} ratio={rat} ***", flush=True)
                    print(f"A0={A0}\nA1={A1}", flush=True)
                    sys.exit(0)
                elif res[0] == "UNSAT":
                    _, tag, dt, stats, out_line = res
                    leaves += 1
                    tot_solve += dt
                    tot_add += stats["add_steps"]
                    tot_del += stats["del_steps"]
                    tot_hints += stats["total_hints"]
                    tot_check += stats["check_sec"]
                    if leaves <= 20 or leaves % 10 == 0 or dt > 1.0:
                        print(
                            f"[UNSAT+LRAT #{leaves} {tag}] solve={dt:.2f}s add={stats['add_steps']} "
                            f"del={stats['del_steps']} hints={stats['total_hints']} check={stats['check_sec']:.2f}s "
                            f"(q={len(pending)} act={len(in_flight)})",
                            flush=True,
                        )
                else:
                    _, case_idx, base, leaf_id, cube, desc, children, dt = res
                    depth = len(cube) + 1
                    nxt_to = 25 if depth == 1 else (45 if depth == 2 else 75)
                    for suf, extra, _ in reversed(children):
                        pending.appendleft((case_idx, base, f"{leaf_id}_{suf}", cube + extra, nxt_to, out_dir, args.solver))
                    print(
                        f"[SPLIT c{case_idx}_{leaf_id} @ d={depth} {desc}] ({dt:.1f}s) -> {len(children)} children "
                        f"(q={len(pending)} act={len(in_flight)})",
                        flush=True,
                    )

    wall = time.perf_counter() - t_wall0
    print(
        f"ALL (4,4,10) q=7 LEAVES VERIFIED UNSAT+LRAT! leaves={leaves} wall={wall:.2f}s "
        f"total_solve={tot_solve:.2f}s add={tot_add} del={tot_del} hints={tot_hints} check={tot_check:.2f}s",
        flush=True,
    )
