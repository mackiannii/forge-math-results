#!/usr/bin/env python3
"""Find exact minimum list count L = |A0| + |A1| at fixed (s, d, n_E).
Uses Sinz sequential-counter cardinality constraints in CNF + cdcl_lrat + lrat_verify.
"""
import os
import subprocess
import sys
from fractions import Fraction
from itertools import combinations

SRC_DIR = os.path.dirname(os.path.abspath(__file__))
if SRC_DIR not in sys.path:
    sys.path.insert(0, SRC_DIR)

from lrat_verify import verify_lrat
from run_sat_pipeline import SOLVER, WORK_DIR, format_lists, parse_model
from sat_encoder import (
    decode_family,
    encode_exact_equality,
    encode_exact_equality_branch,
    exact_verify_family,
    valid_q_range,
)


def add_at_most_k(cnf, lits: list[int], K: int):
    """Sinz sequential counter encoding sum(lits) <= K."""
    n = len(lits)
    if K >= n:
        return
    if K < 0:
        cnf.add()  # empty clause
        return
    if K == 0:
        for l in lits:
            cnf.add(-l)
        return
    s = [[cnf.new_var() for _ in range(K)] for _ in range(n - 1)]
    cnf.add(-lits[0], s[0][0])
    for j in range(1, K):
        cnf.add(-s[0][j])
    for i in range(1, n - 1):
        cnf.add(-lits[i], s[i][0])
        cnf.add(-s[i - 1][0], s[i][0])
        for j in range(1, K):
            cnf.add(-lits[i], -s[i - 1][j - 1], s[i][j])
            cnf.add(-s[i - 1][j], s[i][j])
        cnf.add(-lits[i], -s[i - 1][K - 1])
    cnf.add(-lits[n - 1], -s[n - 2][K - 1])


def solve_with_list_cap(
    s: int,
    d: int,
    n_E: int,
    K: int,
    use_branches: bool = True,
    timeout_s: int = 30,
    work_dir: str = None,
    solver_bin: str = None,
):
    out_dir = work_dir or WORK_DIR
    solver = solver_bin or os.environ.get("CDCL_LRAT_BIN", SOLVER)
    os.makedirs(out_dir, exist_ok=True)

    branches = valid_q_range(s, d, n_E) if use_branches else [None]
    total_add = total_hints = 0
    total_check = 0.0
    for q in branches:
        k1_list = [None]
        if q is not None:
            min_k1 = max(0, 2 * (s - 2) - (n_E - q))
            k1_list = list(range(min_k1, s - 1))
        for k1 in k1_list:
            if q is None:
                cnf, free_var, pet_var, avoid_B, max_free = encode_exact_equality(s, d, n_E)
                tag = f"minL_{s}_{d}_{n_E}_K{K}"
            else:
                cnf, free_var, pet_var, avoid_B, max_free = encode_exact_equality_branch(
                    s, d, n_E, q, pin_color1=k1
                )
                tag = f"minL_{s}_{d}_{n_E}_K{K}_q{q}_k{k1}"

            max_f = n_E - d + 1
            list_lits = []
            fixed_A0 = 0
            for comb in combinations(range(n_E), s):
                U = sum(1 << i for i in comb)
                if s > max_f:
                    fixed_A0 += 1
                else:
                    list_lits.append(-free_var[U])
            for comb in combinations(range(n_E), s - 1):
                P = sum(1 << i for i in comb)
                ap = cnf.new_var()
                cnf.iff_or(ap, [pet_var[(P, c)] for c in range(d)])
                list_lits.append(ap)

            add_at_most_k(cnf, list_lits, K - fixed_A0)

            cnf_path = os.path.join(out_dir, f"{tag}.cnf")
            lrat_path = os.path.join(out_dir, f"{tag}.lrat")
            model_path = os.path.join(out_dir, f"{tag}.model")
            with open(cnf_path, "w") as f:
                f.write(cnf.to_dimacs())
            proc = subprocess.run(
                [solver, cnf_path, "--lrat", lrat_path, "--model", model_path],
                capture_output=True,
                text=True,
                timeout=timeout_s,
            )
            if proc.returncode == 10:
                if os.path.exists(lrat_path):
                    os.remove(lrat_path)
                A0, A1 = decode_family(parse_model(model_path), s, d, n_E, free_var, pet_var)
                old_m, new_m, Wo, Wn, rat = exact_verify_family(A0, A1, s, d, n_E)
                assert rat == Fraction(d, s + d - 1)
                assert len(A0) + len(A1) <= K
                print(
                    f"[SAT {tag}] |A0|={len(A0)} |A1|={len(A1)} total={len(A0)+len(A1)} ratio={rat}",
                    flush=True,
                )
                return ("SAT", A0, A1, tag)
            elif proc.returncode == 20:
                stats = verify_lrat(cnf_path, lrat_path)
                total_add += stats["add_steps"]
                total_hints += stats["total_hints"]
                total_check += stats["check_sec"]
            else:
                raise RuntimeError(f"rc={proc.returncode}")
    print(
        f"[UNSAT+LRAT] ({s},{d},{n_E}) with |A|<={K}: branches={len(branches)} "
        f"add={total_add} hints={total_hints} check={total_check:.3f}s",
        flush=True,
    )
    return ("UNSAT", total_add, total_hints, total_check)


if __name__ == "__main__":
    lo, hi = 1, 30
    best_witness = None
    while lo < hi:
        mid = (lo + hi - 1) // 2
        res = solve_with_list_cap(3, 2, 8, mid, use_branches=True, timeout_s=30)
        if res[0] == "SAT":
            best_witness = res
            hi = len(res[1]) + len(res[2])
        else:
            lo = mid + 1
    print(f"Minimum |A| at (3, 2, 8) = {hi}")
    solve_with_list_cap(3, 2, 8, hi - 1, use_branches=True, timeout_s=60)
    if best_witness:
        A0, A1 = best_witness[1], best_witness[2]
        print("Min-list (3,2,8) A0:", format_lists(A0, 8, 2))
        print("Min-list (3,2,8) A1:", format_lists(A1, 8, 2))
