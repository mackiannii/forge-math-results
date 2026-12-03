#!/usr/bin/env python3
"""Audit canonical orbit + stabilizer lex-leader symmetry breaking on:
  0. Exhaustive 81 -> 4 orbit reduction verification for (4, 4, 10) q=7.
  1. Positive control: (4, 2, 7) q=4 (must STILL be SAT and pass exact_verify_family).
  2. Negative control: (4, 4, 9) q=6 (must be UNSAT+LRAT across all 4 canonical cases).
"""
import concurrent.futures
import os
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from itertools import combinations, permutations, product

SRC_DIR = os.path.dirname(os.path.abspath(__file__))
if SRC_DIR not in sys.path:
    sys.path.insert(0, SRC_DIR)

from lrat_verify import verify_lrat
from q_top_compact import encode_top_q, mask
from sat_encoder import exact_verify_family

SOLVER2 = os.environ.get("CDCL_LRAT2_BIN", os.path.join(SRC_DIR, "cdcl_lrat2"))


def canonical_top_cases(s: int, d: int, n_E: int):
    """Compute canonical orbit reps of (S_0, ..., S_{d-1}) under S_d^diag x S_{s-1}(B*)."""
    b_start = n_E - (s - 1)
    B_elems = list(range(b_start, n_E))
    opts = [tuple(c) for c in combinations(B_elems, s - 2)]
    seen = set()
    reps = []
    for base in product(opts, repeat=d):
        if base in seen:
            continue
        reps.append(base)
        for pd in permutations(range(d)):
            for pB in permutations(B_elems):
                pmap = {B_elems[i]: pB[i] for i in range(s - 1)}
                t = tuple(tuple(sorted(pmap[x] for x in base[pd[c]])) for c in range(d))
                seen.add(t)
    return reps


def verify_81_reduction():
    """Verify exhaustively that S_4^diag x S_3({7,8,9}) partitions all 3^4 = 81
    tuples (S_0, S_1, S_2, S_3) into 4 disjoint canonical orbits for (4, 4, 10) q=7."""
    reps = canonical_top_cases(4, 4, 10)
    assert len(reps) == 4, f"Expected 4 canonical orbits, got {len(reps)}"
    opts = [(7, 8), (7, 9), (8, 9)]
    all_tuples = set(product(opts, repeat=4))
    assert len(all_tuples) == 81
    covered = {}
    orbit_sizes = []
    for idx, base in enumerate(reps):
        orb = set()
        for p4 in permutations(range(4)):
            for p7 in permutations([7, 8, 9]):
                pmap = {7: p7[0], 8: p7[1], 9: p7[2]}
                t = tuple(tuple(sorted(pmap[x] for x in base[p4[c]])) for c in range(4))
                orb.add(t)
        assert not (set(covered) & orb), f"Orbit overlap on canonical case {idx}!"
        for t in orb:
            covered[t] = idx
        orbit_sizes.append(len(orb))
    assert set(covered.keys()) == all_tuples, f"Missing {len(all_tuples - set(covered))} tuples!"
    assert sum(orbit_sizes) == 81
    print(
        f"[AUDIT] Verified S4^diag x S3({{7,8,9}}) partitions all 3^4 = 81 tuples into "
        f"4 disjoint orbits: reps={reps}, orbit_sizes={orbit_sizes}",
        flush=True,
    )
    return reps, orbit_sizes


def apply_perm_general(n_E: int, perm_E: list[int], perm_C: list[int], free_s: dict, pet: dict):
    vmap = {}
    for m, v in free_s.items():
        nm = 0
        for i in range(n_E):
            if (m >> i) & 1:
                nm |= 1 << perm_E[i]
        vmap[v] = free_s[nm]
    for (P, c), v in pet.items():
        nP = 0
        for i in range(n_E):
            if (P >> i) & 1:
                nP |= 1 << perm_E[i]
        vmap[v] = pet[(nP, perm_C[c])]
    return vmap


def add_lex_leader(cnf, order_vars, vmap, max_bits=8):
    prefix_eq = None
    used = 0
    for v in order_vars:
        iv = vmap[v]
        if v == iv:
            continue
        if prefix_eq is None:
            cnf.add(-v, iv)
            used += 1
            if used >= max_bits:
                break
            eq_cur = cnf.new_var()
            cnf.add(-eq_cur, -v, iv)
            cnf.add(-eq_cur, v, -iv)
            cnf.add(v, iv, eq_cur)
            cnf.add(-v, -iv, eq_cur)
            prefix_eq = eq_cur
        else:
            cnf.add(-prefix_eq, -v, iv)
            used += 1
            if used >= max_bits:
                break
            eq_cur = cnf.new_var()
            cnf.add(-eq_cur, prefix_eq)
            cnf.add(-eq_cur, -v, iv)
            cnf.add(-eq_cur, v, -iv)
            cnf.add(-prefix_eq, v, iv, eq_cur)
            cnf.add(-prefix_eq, -v, -iv, eq_cur)
            prefix_eq = eq_cur


def build_canonical_general(s: int, d: int, n_E: int, base, max_H_gens=6, max_bits=8):
    assert n_E > s + d - 2
    q = n_E - (s - 1)
    B_elems = list(range(q, n_E))
    non_pivots = list(range(d, q))
    cnf, fv, pv, av, hit = encode_top_q(s, d, n_E)
    B_star = mask(B_elems)
    cnf.add(av[B_star])
    for c in range(d):
        cnf.add(hit[(B_star | (1 << c), c)])
    for x in non_pivots:
        cnf.add(-fv[B_star | (1 << x)])
    for c in range(d):
        cnf.add(pv[(mask([c] + list(base[c])), c)])

    # Stabilizer H on {0..d-1} U B_elems (non_pivots fixed pointwise)
    H = []
    for pd in permutations(range(d)):
        for pB in permutations(B_elems):
            pmap = {B_elems[i]: pB[i] for i in range(s - 1)}
            if all(tuple(sorted(pmap[x] for x in base[c])) == tuple(base[pd[c]]) for c in range(d)):
                perm_E = list(range(n_E))
                for i in range(d):
                    perm_E[i] = pd[i]
                for i in range(s - 1):
                    perm_E[q + i] = pB[i]
                if perm_E == list(range(n_E)) and list(pd) == list(range(d)):
                    continue
                H.append((perm_E, list(pd)))

    # Order V_H variables near B_star first!
    core = list(range(d)) + B_elems
    V_H = []
    q_cands = sorted(combinations(core, s), key=lambda comb: (-sum(1 for x in comb if x >= q), comb))
    for comb in q_cands:
        V_H.append(fv[mask(comb)])
    p_cands = sorted(combinations(core, s - 1), key=lambda comb: (-sum(1 for x in comb if x >= q), comb))
    for comb in p_cands:
        P = mask(comb)
        for c in range(d):
            V_H.append(pv[(P, c)])

    # Pick small generating / low-support subset of H (prefer swaps of fewest elements)
    H_sel = sorted(H, key=lambda g: sum(1 for i in range(n_E) if g[0][i] != i))[:max_H_gens]
    for pE, pC in H_sel:
        vmap = apply_perm_general(n_E, pE, pC, fv, pv)
        add_lex_leader(cnf, V_H, vmap, max_bits=max_bits)

    # Break S_{non_pivots} adjacent swaps on V_np (ordered by largest overlap with B_star first!)
    def np_vars(x):
        out = []
        sub_q = sorted(combinations(core, s - 1), key=lambda comb: (-sum(1 for u in comb if u >= q), comb))
        for comb in sub_q:
            out.append(fv[mask(list(comb) + [x])])
        sub_p = sorted(combinations(core, s - 2), key=lambda comb: (-sum(1 for u in comb if u >= q), comb))
        for comb in sub_p:
            P = mask(list(comb) + [x])
            for c in range(d):
                out.append(pv[(P, c)])
        return out

    V_np = []
    for x in non_pivots:
        V_np.extend(np_vars(x))
    for idx in range(len(non_pivots) - 1):
        a, b = non_pivots[idx], non_pivots[idx + 1]
        pE = list(range(n_E))
        pE[a], pE[b] = pE[b], pE[a]
        vmap = apply_perm_general(n_E, pE, list(range(d)), fv, pv)
        add_lex_leader(cnf, V_np, vmap, max_bits=max_bits)

    return cnf, fv, pv, av, hit, len(H) + 1


def _run449(item):
    idx, base, tmpdir, solver_bin = item
    cnf, fv, pv, av, hit, hsz = build_canonical_general(4, 4, 9, base)
    cp = os.path.join(tmpdir, f"aud_449_{idx}.cnf")
    lp = os.path.join(tmpdir, f"aud_449_{idx}.lrat")
    mp = os.path.join(tmpdir, f"aud_449_{idx}.mod")
    with open(cp, "w") as f:
        f.write(cnf.to_dimacs())
    t0 = time.perf_counter()
    pr = subprocess.run(
        [solver_bin, cp, "--lrat", lp, "--model", mp, "--probe", "--luby", "0", "--lbd-keep", "5", "--db-cap", "12000"],
        capture_output=True,
        text=True,
    )
    assert pr.returncode == 20, f"449 case {idx} returned {pr.returncode}: {pr.stderr}"
    st = verify_lrat(cp, lp)
    return idx, base, time.perf_counter() - t0, st


if __name__ == "__main__":
    # 0. Exhaustive 81 -> 4 canonical orbit reduction check for (4, 4, 10) q=7
    verify_81_reduction()

    solver_bin = os.environ.get("CDCL_LRAT2_BIN", SOLVER2)
    assert os.path.isfile(solver_bin) and os.access(solver_bin, os.X_OK), (
        f"Solver binary not found/executable: {solver_bin} (set CDCL_LRAT2_BIN or compile src/cdcl_lrat2.cpp)"
    )

    with tempfile.TemporaryDirectory(prefix="audit_q7_cnc_") as tmpdir:
        # 1. Positive control (4, 2, 7) q=4
        reps427 = canonical_top_cases(4, 2, 7)
        print(f"(4,2,7) q=4 canonical cases: {len(reps427)} -> {reps427}", flush=True)
        sat_cnt = 0
        for idx, base in enumerate(reps427):
            cnf, fv, pv, av, hit, hsz = build_canonical_general(4, 2, 7, base)
            cp = os.path.join(tmpdir, f"aud_427_{idx}.cnf")
            lp = os.path.join(tmpdir, f"aud_427_{idx}.lrat")
            mp = os.path.join(tmpdir, f"aud_427_{idx}.mod")
            with open(cp, "w") as f:
                f.write(cnf.to_dimacs())
            pr = subprocess.run(
                [solver_bin, cp, "--lrat", lp, "--model", mp, "--probe"],
                capture_output=True,
                text=True,
            )
            if pr.returncode == 10:
                sat_cnt += 1
                with open(mp) as mf:
                    mod = {abs(int(t)): (int(t) > 0) for t in mf.read().split() if int(t) != 0}
                A0 = [m for m, v in fv.items() if not mod[v]]
                A1 = [P | (1 << (7 + c)) for (P, c), v in pv.items() if mod[v]]
                _, _, Wo, Wn, rat = exact_verify_family(A0, A1, 4, 2, 7)
                assert rat == Fraction(2, 5)
                print(f"  [PASS SAT] case {idx}: |A0|={len(A0)} |A1|={len(A1)} ratio={rat}", flush=True)
            else:
                assert pr.returncode == 20, f"427 case {idx} returned {pr.returncode}"
                st = verify_lrat(cp, lp)
                print(f"  [UNSAT+LRAT] case {idx}: add={st['add_steps']} hints={st['total_hints']}", flush=True)
        assert sat_cnt >= 1, "POSITIVE CONTROL FAILED!"

        # 2. Negative control (4, 4, 9) q=6
        reps449 = canonical_top_cases(4, 4, 9)
        print(f"(4,4,9) q=6 canonical cases: {len(reps449)}", flush=True)
        jobs = [(idx, base, tmpdir, solver_bin) for idx, base in enumerate(reps449)]
        with concurrent.futures.ProcessPoolExecutor(max_workers=4) as ex:
            for idx, base, dt, st in ex.map(_run449, jobs):
                print(
                    f"  [PASS UNSAT+LRAT] (4,4,9) q=6 case {idx} {base}: "
                    f"solve={dt:.2f}s add={st['add_steps']} hints={st['total_hints']} check={st['check_sec']:.2f}s",
                    flush=True,
                )
