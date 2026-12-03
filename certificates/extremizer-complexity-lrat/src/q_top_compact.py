#!/usr/bin/env python3
"""Compact exact CNF encoder for the top-rank boundary q = n_E - (s - 1)
(every avoiding minimal transversal has size q => every avoid_B has size s-1
and every max_free has size s; valid whenever n_E > s + d - 2).

Validated 1-to-1 against sat_encoder.encode_exact_equality_branch.
"""
from itertools import combinations
import os
import sys

SRC_DIR = os.path.dirname(os.path.abspath(__file__))
if SRC_DIR not in sys.path:
    sys.path.insert(0, SRC_DIR)
from sat_encoder import CNFBuilder


def mask(xs):
    return sum(1 << x for x in xs)


def encode_top_q(s: int, d: int, n_E: int):
    """Exact CNF for (s, d, n_E) under the assumption that every avoid_B has size s - 1
    (which holds iff q_min = n_E - s + 1, valid when n_E > s + d - 2)."""
    assert n_E > s + d - 2
    cnf = CNFBuilder()

    # Core variables:
    # 1. free_s[Q] for |Q| = s
    # 2. avoid[B] for |B| = s - 1
    # 3. pet[(P, c)] for |P| = s - 1, c in 0..d-1
    # 4. any_pet[P] for |P| = s - 1
    # 5. hit[(Q, c)] for |Q| = s, c in 0..d-1
    free_s = {}
    for comb in combinations(range(n_E), s):
        free_s[mask(comb)] = cnf.new_var()

    avoid = {}
    pet = {}
    any_pet = {}
    for comb in combinations(range(n_E), s - 1):
        P = mask(comb)
        avoid[P] = cnf.new_var()
        for c in range(d):
            pet[(P, c)] = cnf.new_var()
        ap = cnf.new_var()
        any_pet[P] = ap
        cnf.iff_or(ap, [pet[(P, c)] for c in range(d)])
        # At most one color per petal + avoid[P] <-> ~any_pet[P]
        cnf.add(avoid[P], ap)
        # Every petal P must extend to at least one free s-set (since max_free has size s, not s-1!)
        cnf.add(*([-ap] + [free_s[P | (1 << x)] for x in range(n_E) if not ((P >> x) & 1)]))
        for c1 in range(d):
            cnf.add(-avoid[P], -pet[(P, c1)])
            for c2 in range(c1 + 1, d):
                cnf.add(-pet[(P, c1)], -pet[(P, c2)])

    hit = {}
    for comb in combinations(range(n_E), s):
        Q = mask(comb)
        for c in range(d):
            hit[(Q, c)] = cnf.new_var()
        # Mutual exclusion of hit[Q, c] (free Q has a unique petal, hence unique color)
        for c1 in range(d):
            cnf.add(-hit[(Q, c1)], free_s[Q])
            for c2 in range(c1 + 1, d):
                cnf.add(-hit[(Q, c1)], -hit[(Q, c2)])
        # free_s[Q] -> OR_c hit[Q, c]
        cnf.add(*([-free_s[Q]] + [hit[(Q, c)] for c in range(d)]))

        sub_ps = [mask(p) for p in combinations(comb, s - 1)]
        # hit[Q, c] -> OR_{P < Q} pet[P, c]
        for c in range(d):
            cnf.add(*([-hit[(Q, c)]] + [pet[(P, c)] for P in sub_ps]))
        # free_s[Q] /\ pet[P, c] -> hit[Q, c]  (and free_s[Q] /\ any_pet[P1] /\ any_pet[P2] -> False!)
        for P in sub_ps:
            for c in range(d):
                cnf.add(-free_s[Q], -pet[(P, c)], hit[(Q, c)])
        for i in range(len(sub_ps)):
            for j in range(i + 1, len(sub_ps)):
                cnf.add(-free_s[Q], -any_pet[sub_ps[i]], -any_pet[sub_ps[j]])
        # (P2)(b): free_s[Q] /\ any_pet[P] -> avoid[P'] for all P' != P inside Q!
        for P in sub_ps:
            for P2 in sub_ps:
                if P2 != P:
                    cnf.add(-free_s[Q], -any_pet[P], avoid[P2])

    # Every (s+1)-set has at least one non-free s-subset (no free (s+1)-set!)
    for comb in combinations(range(n_E), s + 1):
        m = mask(comb)
        cnf.add(*[-free_s[m ^ (1 << x)] for x in comb])

    # (P3): For every B (|B| = s - 1) and color c: avoid[B] -> exactly one x not in B has hit[B+x, c]
    for comb in combinations(range(n_E), s - 1):
        B = mask(comb)
        ab = avoid[B]
        outside = [x for x in range(n_E) if not ((B >> x) & 1)]
        for c in range(d):
            cnf.exactly_one([hit[(B | (1 << x), c)] for x in outside], cond=ab)

    # Every (s-2)-set lies in at least one avoid[B]
    for comb in combinations(range(n_E), s - 2):
        Y = mask(comb)
        cnf.add(*[avoid[Y | (1 << x)] for x in range(n_E) if not ((Y >> x) & 1)])

    return cnf, free_s, pet, avoid, hit


if __name__ == "__main__":
    from sat_encoder import encode_exact_equality_branch, exact_verify_family

    def solve_all_proj(cnf, proj_vars):
        clauses = [list(c) for c in cnf.clauses]
        n = cnf.num_vars
        found = set()

        def prop(assign):
            changed = True
            while changed:
                changed = False
                for cl in clauses:
                    un = []
                    sat = False
                    for lit in cl:
                        v = abs(lit)
                        if v in assign:
                            if (lit > 0) == assign[v]:
                                sat = True
                                break
                        else:
                            un.append(lit)
                    if sat:
                        continue
                    if not un:
                        return None
                    if len(un) == 1:
                        assign[abs(un[0])] = un[0] > 0
                        changed = True
            return assign

        def dpll(assign):
            assign = prop(dict(assign))
            if assign is None:
                return
            if len(assign) == n:
                found.add(tuple((v, assign[v]) for v in proj_vars))
                return
            bv = next((v for v in proj_vars if v not in assign), None) or next(
                v for v in range(1, n + 1) if v not in assign
            )
            for val in (False, True):
                na = dict(assign)
                na[bv] = val
                dpll(na)

        dpll({})
        return found

    cnf1, fv1, pv1, _, _ = encode_exact_equality_branch(3, 2, 5, 3)
    proj1 = sorted(list(fv1.values()) + list(pv1.values()))
    cnf2, free2, pet2, avoid2, hit2 = encode_top_q(3, 2, 5)
    B_star = mask([3, 4])
    cnf2.add(avoid2[B_star])
    cnf2.add(hit2[(B_star | (1 << 0), 0)])
    cnf2.add(hit2[(B_star | (1 << 1), 1)])
    cnf2.add(-free2[B_star | (1 << 2)])
    cnf2.add(pet2[(mask([0, 3]), 0)])
    s1 = solve_all_proj(cnf1, proj1)
    s2 = solve_all_proj(cnf2, sorted(list(free2.values()) + list(pet2.values())))
    assert len(s1) == len(s2)
    print(f"(3,2,5) q=3 solutions: full={len(s1)} compact={len(s2)}")
    for sol in list(s2)[:2]:
        m = dict(sol)
        A0 = [mm for mm, v in free2.items() if not m[v]]
        A1 = [P | (1 << (5 + c)) for (P, c), v in pet2.items() if m[v]]
        om, nm, Wo, Wn, rat = exact_verify_family(A0, A1, 3, 2, 5)
        print("  Compact sol check: ratio=", rat, "A0=", len(A0), "A1=", len(A1))
