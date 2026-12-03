#!/usr/bin/env python3
"""Brute-force validation of sat_encoder.py against exhaustive family enumeration."""
import os
import sys

SRC_DIR = os.path.dirname(os.path.abspath(__file__))
if SRC_DIR not in sys.path:
    sys.path.insert(0, SRC_DIR)

from fractions import Fraction
from itertools import combinations, product
from sat_encoder import decode_family, encode_exact_equality, exact_verify_family


def solve_cnf_all_projected(cnf, proj_vars):
    """Simple exact DPLL solver enumerating all distinct assignments to proj_vars."""
    clauses = [list(c) for c in cnf.clauses]
    n = cnf.num_vars
    found = set()

    def propagate(assign, clauses):
        changed = True
        while changed:
            changed = False
            for cl in clauses:
                unassigned = []
                sat = False
                for lit in cl:
                    v = abs(lit)
                    if v in assign:
                        if (lit > 0) == assign[v]:
                            sat = True
                            break
                    else:
                        unassigned.append(lit)
                if sat:
                    continue
                if not unassigned:
                    return None
                if len(unassigned) == 1:
                    lit = unassigned[0]
                    assign[abs(lit)] = lit > 0
                    changed = True
        return assign

    def dpll(assign):
        assign = propagate(dict(assign), clauses)
        if assign is None:
            return
        if len(assign) == n:
            found.add(tuple((v, assign[v]) for v in proj_vars))
            return
        branch_v = None
        for v in proj_vars:
            if v not in assign:
                branch_v = v
                break
        if branch_v is None:
            for v in range(1, n + 1):
                if v not in assign:
                    branch_v = v
                    break
        for val in (False, True):
            na = dict(assign)
            na[branch_v] = val
            dpll(na)

    dpll({})
    return found


def brute_force_all_families(s, d, n_E, allow_multi_D=True):
    n_tot = n_E + d
    D_mask = ((1 << d) - 1) << n_E
    all_s_sets = [sum(1 << x for x in c) for c in combinations(range(n_tot), s)]
    if not allow_multi_D:
        all_s_sets = [L for L in all_s_sets if (L & D_mask).bit_count() <= 1]

    def min_hits(A):
        hits = {m for m in range(1 << n_tot) if all(m & L for L in A)}
        return [m for m in hits if not any((m ^ (1 << i)) in hits for i in range(n_tot) if m & (1 << i))]

    target = Fraction(d, s + d - 1)
    attaining = []
    for mask in range(1 << len(all_s_sets)):
        A = [all_s_sets[i] for i in range(len(all_s_sets)) if (mask >> i) & 1]
        old_m = min_hits(A)
        new_m = min_hits(A + [D_mask])
        Wo = sum((Fraction(1, s ** m.bit_count()) for m in old_m), Fraction())
        Wn = sum((Fraction(1, s ** m.bit_count()) for m in new_m), Fraction())
        if Wn / Wo == target:
            A0 = tuple(sorted(L for L in A if (L & D_mask) == 0))
            A1 = tuple(sorted(L for L in A if (L & D_mask) != 0))
            attaining.append((A0, A1))
    return set(attaining)


if __name__ == "__main__":
    for s, d, n_E, full_brute in [
        (2, 2, 2, True),
        (2, 2, 3, True),
        (3, 2, 3, True),
        (3, 2, 4, False),
        (3, 3, 4, False),
    ]:
        cnf, free_var, pet_var, avoid_B, max_free = encode_exact_equality(s, d, n_E)
        print(f"({s},{d},{n_E}): vars={cnf.num_vars}, clauses={len(cnf.clauses)}")
        proj = sorted(
            [
                free_var[sum(1 << i for i in c)]
                for c in combinations(range(n_E), s)
                if sum(1 << i for i in c) in free_var
            ]
            + list(pet_var.values())
        )
        sols = solve_cnf_all_projected(cnf, proj)
        sat_families = set()
        for sol in sols:
            model = dict(sol)
            A0, A1 = decode_family(model, s, d, n_E, free_var, pet_var)
            _, _, Wo, Wn, ratio = exact_verify_family(A0, A1, s, d, n_E)
            assert ratio == Fraction(d, s + d - 1), (s, d, n_E, ratio)
            sat_families.add((tuple(A0), tuple(A1)))

        if full_brute:
            bf = brute_force_all_families(s, d, n_E, allow_multi_D=True)
        else:
            ext_lists = [sum(1 << i for i in c) for c in combinations(range(n_E), s)]
            petals = [sum(1 << i for i in c) for c in combinations(range(n_E), s - 1)]
            bf = set()
            for m0 in range(1 << len(ext_lists)):
                A0 = [ext_lists[i] for i in range(len(ext_lists)) if (m0 >> i) & 1]
                for cols in product(range(-1, d), repeat=len(petals)):
                    A1 = [petals[j] | (1 << (n_E + cols[j])) for j in range(len(petals)) if cols[j] >= 0]
                    _, _, _, _, ratio = exact_verify_family(A0, A1, s, d, n_E)
                    if ratio == Fraction(d, s + d - 1):
                        bf.add((tuple(sorted(A0)), tuple(sorted(A1))))
        print(f"  SAT count={len(sat_families)}, brute-force count={len(bf)}")
        assert sat_families == bf, f"Mismatch! SAT-BF={sat_families - bf}, BF-SAT={bf - sat_families}"
    print("ALL VALIDATION TESTS PASSED 100%!")
