"""Exact, complete SAT (DIMACS CNF) encoder for equality W_s(A + D)/W_s(A) = d/(s+d-1)
at fixed (s, d, n_E) with 2 <= d <= s and n_E >= s + d - 2.

Zero heuristic assumptions: directly encodes the necessary and sufficient
instance-wise criterion of minimum-palette.md sections 2 and 3.
"""
from fractions import Fraction
from itertools import combinations


def popcount(x: int) -> int:
    return x.bit_count()


class CNFBuilder:
    def __init__(self):
        self.num_vars = 0
        self.clauses = []
        self.names = {}

    def new_var(self, name: str = None) -> int:
        self.num_vars += 1
        if name is not None:
            self.names[name] = self.num_vars
        return self.num_vars

    def add(self, *lits: int):
        self.clauses.append(list(lits))

    def iff_and(self, y: int, xs: list[int]):
        """y <-> AND(xs)"""
        if not xs:
            self.add(y)
            return
        # y -> x_i
        for x in xs:
            self.add(-y, x)
        # (AND x_i) -> y  ===  (OR -x_i) \/ y
        self.add(*([-x for x in xs] + [y]))

    def iff_or(self, y: int, xs: list[int]):
        """y <-> OR(xs)"""
        if not xs:
            self.add(-y)
            return
        # x_i -> y
        for x in xs:
            self.add(-x, y)
        # y -> OR x_i
        self.add(*([-y] + list(xs)))

    def exactly_one(self, xs: list[int], cond: int = None):
        """If cond is None: exactly one of xs is True.
        If cond is not None: cond -> exactly one of xs is True."""
        if cond is None:
            self.add(*xs)
            for i in range(len(xs)):
                for j in range(i + 1, len(xs)):
                    self.add(-xs[i], -xs[j])
        else:
            self.add(*([-cond] + list(xs)))
            for i in range(len(xs)):
                for j in range(i + 1, len(xs)):
                    self.add(-cond, -xs[i], -xs[j])

    def to_dimacs(self) -> str:
        lines = [f"p cnf {self.num_vars} {len(self.clauses)}"]
        for cl in self.clauses:
            lines.append(" ".join(map(str, cl)) + " 0")
        return "\n".join(lines) + "\n"


def encode_exact_equality(s: int, d: int, n_E: int, max_f_cap: int = None):
    assert 2 <= d <= s
    assert n_E >= s + d - 2
    cnf = CNFBuilder()

    max_f = n_E - d + 1  # every A0-free set has size <= n_E - d + 1
    if max_f_cap is not None:
        max_f = min(max_f, max_f_cap)
    assert max_f >= s - 1

    # Variables:
    # 1. free[X] for s <= |X| <= max_f.
    #    (For |X| < s, free is constant True; for |X| = max_f + 1, free is constant False.)
    free_var = {}
    for k in range(s, max_f + 1):
        for comb in combinations(range(n_E), k):
            m = sum(1 << i for i in comb)
            free_var[m] = cnf.new_var(f"free_{m}")

    # Monotonicity and exact definition of free[X]:
    # For k = s+1 .. max_f: free[X] <-> AND_{x in X} free[X \ {x}]
    for k in range(s + 1, max_f + 1):
        for comb in combinations(range(n_E), k):
            m = sum(1 << i for i in comb)
            subs = [free_var[m ^ (1 << i)] for i in comb]
            cnf.iff_and(free_var[m], subs)

    # For k = max_f + 1 (if <= n_E): free[X] = False, so NOT all (max_f)-subsets are free
    if max_f + 1 <= n_E:
        for comb in combinations(range(n_E), max_f + 1):
            m = sum(1 << i for i in comb)
            if max_f >= s:
                cnf.add(*[-free_var[m ^ (1 << i)] for i in comb])
            else:
                # max_f < s cannot happen since max_f >= s - 1 >= 1, wait if max_f == s - 1,
                # then all (s-1)-subsets are free, so free[X]=False means X (size s) is NOT free,
                # wait: if max_f == s - 1, then k = s, and free_var ALREADY wasn't created for k=s!
                # Wait: when max_f == s - 1 (i.e. n_E == s + d - 2), free[X] for |X| = s is constant False!
                pass

    # 2. Petals: pet[(P, c)] for |P| = s - 1, c in 0..d-1.
    #    Also has_pet_c[(X, c)] for s-1 <= |X| <= max_f, and any_pet[X] for s-1 <= |X| <= max_f.
    pet_var = {}
    has_pet_c = {}
    any_pet = {}

    petals = [sum(1 << i for i in comb) for comb in combinations(range(n_E), s - 1)]
    for P in petals:
        for c in range(d):
            v = cnf.new_var(f"pet_{P}_{c}")
            pet_var[(P, c)] = v
            has_pet_c[(P, c)] = v
        # At most one color per petal P
        for c1 in range(d):
            for c2 in range(c1 + 1, d):
                cnf.add(-pet_var[(P, c1)], -pet_var[(P, c2)])
        ap = cnf.new_var(f"any_pet_{P}")
        any_pet[P] = ap
        cnf.iff_or(ap, [pet_var[(P, c)] for c in range(d)])

    for k in range(s, max_f + 1):
        for comb in combinations(range(n_E), k):
            m = sum(1 << i for i in comb)
            for c in range(d):
                v = cnf.new_var(f"has_pet_c_{m}_{c}")
                has_pet_c[(m, c)] = v
                cnf.iff_or(v, [has_pet_c[(m ^ (1 << i), c)] for i in comb])
            ap = cnf.new_var(f"any_pet_{m}")
            any_pet[m] = ap
            cnf.iff_or(ap, [has_pet_c[(m, c)] for c in range(d)])

    # Helper to query free / any_pet safely for all sizes 0 .. max_f + 1
    def is_free_lit(m: int):
        k = popcount(m)
        if k < s:
            return True
        if k > max_f:
            return False
        return free_var[m]

    def has_any_pet_lit(m: int):
        k = popcount(m)
        if k < s - 1:
            return False
        return any_pet[m]

    # 3. max_free[F] for s - 1 <= |F| <= max_f:
    #    max_free[F] <-> free[F] AND AND_{y in E \ F} ~free[F + y]
    max_free = {}
    for k in range(s - 1, max_f + 1):
        for comb in combinations(range(n_E), k):
            F = sum(1 << i for i in comb)
            mf = cnf.new_var(f"max_free_{F}")
            max_free[F] = mf
            conjs = []
            f_lit = is_free_lit(F)
            if f_lit is False:
                cnf.add(-mf)
                continue
            elif f_lit is not True:
                conjs.append(f_lit)
            ok = True
            for y in range(n_E):
                if (F >> y) & 1:
                    continue
                fy_lit = is_free_lit(F | (1 << y))
                if fy_lit is True:
                    ok = False
                    break
                elif fy_lit is not False:
                    conjs.append(-fy_lit)
            if not ok:
                cnf.add(-mf)
            else:
                cnf.iff_and(mf, conjs)

    # Helper variables indexed by F = B | {x} (shared across all B -> F transitions!)
    # blocked[F] <-> (~free[F] \/ any_pet[F]) for s - 1 <= |F| <= max_f
    blocked_var = {}
    for k in range(s - 1, max_f + 1):
        for comb in combinations(range(n_E), k):
            F = sum(1 << i for i in comb)
            fF = is_free_lit(F)
            apF = has_any_pet_lit(F)
            if fF is False or apF is True:
                blocked_var[F] = True
            elif fF is True and apF is False:
                blocked_var[F] = False
            elif fF is True:
                blocked_var[F] = apF
            elif apF is False:
                blocked_var[F] = -fF
            else:
                blk = cnf.new_var(f"blocked_{F}")
                cnf.add(-blk, -fF, apF)
                cnf.add(fF, blk)
                cnf.add(-apF, blk)
                blocked_var[F] = blk

    # 4. avoid_B[B] for s - 2 <= |B| <= n_E - d (= max_f - 1):
    #    avoid_B[B] <-> free[B] AND ~any_pet[B] AND AND_{x in E \ B} blocked[B+x]
    avoid_B = {}
    for k in range(s - 2, max_f):  # max_f - 1 = n_E - d
        for comb in combinations(range(n_E), k):
            B = sum(1 << i for i in comb)
            ab = cnf.new_var(f"avoid_B_{B}")
            avoid_B[B] = ab
            conjs = []
            fb = is_free_lit(B)
            if fb is False:
                cnf.add(-ab)
                continue
            elif fb is not True:
                conjs.append(fb)
            apb = has_any_pet_lit(B)
            if apb is True:
                cnf.add(-ab)
                continue
            elif apb is not False:
                conjs.append(-apb)
            ok = True
            for x in range(n_E):
                if (B >> x) & 1:
                    continue
                Bx = B | (1 << x)
                blk = blocked_var[Bx]
                if blk is False:
                    ok = False
                    break
                elif blk is not True:
                    conjs.append(blk)
            if not ok:
                cnf.add(-ab)
            else:
                cnf.iff_and(ab, conjs)

    # Shared hit_c[F, c] <-> (max_free[F] /\ has_pet_c[F, c]) for s - 1 <= |F| <= max_f
    hit_c = {}
    for k in range(s - 1, max_f + 1):
        for comb in combinations(range(n_E), k):
            F = sum(1 << i for i in comb)
            mf = max_free[F]
            for c in range(d):
                hc = cnf.new_var(f"hit_c_{F}_{c}")
                cnf.iff_and(hc, [mf, has_pet_c[(F, c)]])
                hit_c[(F, c)] = hc

    # 5. Criterion constraints:
    # (P2) For every F with s-1 <= |F| <= max_f:
    #   (a) max_free[F] -> any_pet[F]
    #   (b) For every P <= F (|P| = s-1) and every y in P:
    #       (max_free[F] /\ has_pet[P]) -> avoid_B[F \ {y}]
    for k in range(s - 1, max_f + 1):
        for comb in combinations(range(n_E), k):
            F = sum(1 << i for i in comb)
            mf = max_free[F]
            cnf.add(-mf, any_pet[F])
            for p_comb in combinations(comb, s - 1):
                P = sum(1 << i for i in p_comb)
                hp = any_pet[P]
                for y in p_comb:
                    ab_var = avoid_B[F ^ (1 << y)]
                    cnf.add(-mf, -hp, ab_var)

    # (P3) For every B with s-2 <= |B| <= max_f - 1:
    #   (a) avoid_B[B] /\ free[B+x] -> max_free[B+x]  for all x in E \ B
    #   (b) avoid_B[B] -> EXACTLY ONE x in E \ B satisfies hit_c[B+x, c]
    for k in range(s - 2, max_f):
        for comb in combinations(range(n_E), k):
            B = sum(1 << i for i in comb)
            ab = avoid_B[B]
            outside = [x for x in range(n_E) if not ((B >> x) & 1)]
            # (a) free[B+x] -> max_free[B+x] when avoid_B[B]
            for x in outside:
                Bx = B | (1 << x)
                fbx = is_free_lit(Bx)
                if fbx is True:
                    cnf.add(-ab, max_free[Bx])
                elif fbx is not False:
                    cnf.add(-ab, -fbx, max_free[Bx])
            # (b) for each c in 0..d-1, exactly one x has hit_c[B+x, c]
            for c in range(d):
                pivs = [hit_c[(B | (1 << x), c)] for x in outside]
                cnf.exactly_one(pivs, cond=ab)

    # Existence of at least one avoiding transversal (guaranteed since E hits all lists, helps UP):
    cnf.add(*[avoid_B[B] for B in avoid_B])

    return cnf, free_var, pet_var, avoid_B, max_free


def valid_q_range(s: int, d: int, n_E: int) -> list[int]:
    """Return the complete WLOG range of minimum avoiding transversal sizes q."""
    if n_E < s + d - 2:
        return []
    if n_E == s + d - 2:
        return [d]
    # For n_E > s + d - 2, we proved every avoiding Q has |B| >= s - 1, so q <= n_E - (s - 1).
    return list(range(d, n_E - s + 2))


def encode_exact_equality_branch(s: int, d: int, n_E: int, q: int, pin_color1: int = None, max_f_cap: int = None):
    """Exact equality encoding with WLOG symmetry breaking for a fixed minimum
    avoiding transversal size q in valid_q_range(s, d, n_E).

    Disjoint union over all q in valid_q_range(s, d, n_E) is 100% complete (sound & exhaustive).
    WLOG we permute E = {0..n_E-1} so that:
      - Q* = {0..q-1} is an avoiding minimal transversal of minimum size q (B* = {q..n_E-1}).
      - Pivot for color c in 0..d-1 is x_c = c.
      - Unique petal of B* + 0 is P_0 = {0} union {q..q+s-3}.
      - Optionally, if pin_color1 = k1 is given (number of points shared by S_1 = P_1\\{1}
        with S_0 = {q..q+s-3}), WLOG S_1 = {q..q+k1-1} union {q+s-2..q+2s-5-k1}.
    """
    assert q in valid_q_range(s, d, n_E)
    cnf, free_var, pet_var, avoid_B, max_free = encode_exact_equality(s, d, n_E, max_f_cap=max_f_cap)

    # B* = {q, ..., n_E - 1}
    B_star = sum(1 << i for i in range(q, n_E))
    cnf.add(avoid_B[B_star])

    # Minimality of q: no avoiding transversal has size < q (i.e. |B| > n_E - q)
    for B, ab_var in avoid_B.items():
        if popcount(B) > n_E - q:
            cnf.add(-ab_var)

    # Pivots 0..d-1 in Q* for colors 0..d-1
    for c in range(d):
        Bc = B_star | (1 << c)
        cnf.add(max_free[Bc])
        # Since Bc is max_free with color c and B* is petal-free,
        # the unique petal in Bc must contain c and lie inside Bc.
        # In particular, at least one (s-1)-subset of Bc containing c has pet[P, c]
        opts = [pet_var[(sum(1 << i for i in comb) | (1 << c), c)]
                for comb in combinations(range(q, n_E), s - 2)]
        cnf.add(*opts)

    # Non-pivots in Q* must violate free[B* + x]
    for x in range(d, q):
        Bx = B_star | (1 << x)
        if popcount(Bx) >= s:
            cnf.add(-free_var[Bx])

    # WLOG fix P_0 = {0} union {q .. q+s-3} as the color-0 petal in B* + 0
    S0 = list(range(q, q + s - 2))
    P0 = (1 << 0) | sum(1 << i for i in S0)
    cnf.add(pet_var[(P0, 0)])

    # Optional WLOG pinning of color-1 petal S1 intersection size k1 = |S1 & S0|
    if pin_color1 is not None:
        R = list(range(q + s - 2, n_E))
        k1 = pin_color1
        assert 0 <= k1 <= len(S0) and 0 <= (s - 2 - k1) <= len(R)
        S1 = S0[:k1] + R[: (s - 2 - k1)]
        P1 = (1 << 1) | sum(1 << i for i in S1)
        cnf.add(pet_var[(P1, 1)])

    return cnf, free_var, pet_var, avoid_B, max_free


def decode_family(model: dict[int, bool], s: int, d: int, n_E: int, free_var, pet_var):
    """Extract (A_0, A_1) lists as bitmasks over E (bits 0..n_E-1) and D (bits n_E..n_E+d-1)."""
    A0 = []
    max_f = n_E - d + 1
    for comb in combinations(range(n_E), s):
        m = sum(1 << i for i in comb)
        if s > max_f:
            A0.append(m)  # free is constant False when max_f == s - 1
        else:
            if not model[free_var[m]]:
                A0.append(m)
    A1 = []
    for (P, c), var in pet_var.items():
        if model[var]:
            A1.append(P | (1 << (n_E + c)))
    return sorted(A0), sorted(A1)


def exact_verify_family(A0, A1, s: int, d: int, n_E: int):
    """Independently compute all minimal transversals of A = A0 + A1 and A + {D}
    using exact Fractions (with zero assumptions!)."""
    n_tot = n_E + d
    D_mask = ((1 << d) - 1) << n_E
    A = list(A0) + list(A1)
    assert all(L.bit_count() == s for L in A)
    assert len(set(A)) == len(A)

    def min_hits(lists):
        hits = []
        for m in range(1 << n_tot):
            if all(m & L for L in lists):
                hits.append(m)
        hit_set = set(hits)
        mins = []
        for m in hits:
            minimal = True
            for i in range(n_tot):
                if (m >> i) & 1:
                    if (m ^ (1 << i)) in hit_set:
                        minimal = False
                        break
            if minimal:
                mins.append(m)
        return mins

    old_mins = min_hits(A)
    new_mins = min_hits(A + [D_mask])
    W_old = sum((Fraction(1, s ** m.bit_count()) for m in old_mins), Fraction())
    W_new = sum((Fraction(1, s ** m.bit_count()) for m in new_mins), Fraction())
    return old_mins, new_mins, W_old, W_new, W_new / W_old
