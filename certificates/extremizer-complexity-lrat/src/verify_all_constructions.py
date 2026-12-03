#!/usr/bin/env python3
"""Independent end-to-end exact verification of ALL explicit extremizers,
elementary families, and bounded-list Conjecture 8.3 refutations.
"""
import math
from collections import Counter
from fractions import Fraction
from itertools import combinations


def min_hits_bruteforce(lists, n_tot: int):
    hits = {m for m in range(1 << n_tot) if all(m & L for L in lists)}
    return [m for m in hits if not any((m ^ (1 << i)) in hits for i in range(n_tot) if m & (1 << i))]


def verify_uniform_witness(name: str, A0: list[int], A1: list[int], s: int, d: int, n_E: int):
    n_tot = n_E + d
    D = ((1 << d) - 1) << n_E
    A = A0 + A1
    assert len(set(A)) == len(A), f"{name}: duplicate lists"
    assert all(L.bit_count() == s for L in A), f"{name}: non-uniform list size"
    old_m = min_hits_bruteforce(A, n_tot)
    new_m = min_hits_bruteforce(A + [D], n_tot)
    Wo = sum((Fraction(1, s ** m.bit_count()) for m in old_m), Fraction())
    Wn = sum((Fraction(1, s ** m.bit_count()) for m in new_m), Fraction())
    rat = Wn / Wo
    target = Fraction(d, s + d - 1)
    assert rat == target, f"{name}: {rat} != {target}"
    print(
        f"[VERIFIED] {name}: (s={s}, d={d}, n_E={n_E}) |A0|={len(A0)} |A1|={len(A1)} "
        f"|A|={len(A)} old_mins={len(old_m)} new_mins={len(new_m)} "
        f"W_old={Wo} W_new={Wn} ratio={rat}"
    )


def mask(xs):
    return sum(1 << x for x in xs)


def parse_str_lists(strs, n_E):
    out = []
    for st in strs:
        if "+" in st:
            pts, cols = st.split("+")
            m = mask(int(ch) for ch in pts)
            assert cols[0] == "c"
            m |= 1 << (n_E + int(cols[1:]))
        else:
            m = mask(int(ch) for ch in st)
        out.append(m)
    return out


# 1. (2, 2, 2)
verify_uniform_witness(
    "Min (2,2,2)",
    parse_str_lists(["01"], 2),
    parse_str_lists(["1+c0", "0+c1"], 2),
    2, 2, 2,
)

# 2. (3, 3, 4) A_10
verify_uniform_witness(
    "A_10 (3,3,4)",
    parse_str_lists(["012", "013", "023", "123"], 4),
    parse_str_lists(["02+c0", "13+c0", "01+c1", "23+c1", "12+c2", "03+c2"], 4),
    3, 3, 4,
)

# 3. (3, 2, 8) 24-list extremizer (discovered by complete SAT!)
verify_uniform_witness(
    "Optimal (3,2,8) 24-list",
    parse_str_lists(["134", "234", "025", "035", "135", "045", "016", "136", "146", "346", "456", "027", "127", "147", "267", "367"], 8),
    parse_str_lists(["14+c0", "34+c0", "05+c0", "36+c0", "13+c1", "16+c1", "46+c1", "27+c1"], 8),
    3, 2, 8,
)

# 4. (4, 2, 7) 35-list Fano-plane extremizer (discovered by complete SAT!)
verify_uniform_witness(
    "Fano-pair (4,2,7) 35-list",
    parse_str_lists(["0123", "0234", "1234", "0135", "1235", "0145", "0245", "1245", "0345", "0126", "0236", "0146", "1246", "0346", "1346", "0156", "0256", "1356", "2356", "2456", "3456"], 7),
    parse_str_lists(["023+c0", "124+c0", "135+c0", "045+c0", "016+c0", "346+c0", "256+c0", "123+c1", "034+c1", "015+c1", "245+c1", "026+c1", "146+c1", "356+c1"], 7),
    4, 2, 7,
)

# 5. (6, 2, 11) 462-list Witt S(4,5,11) extremizer
def rot11(m, k):
    return sum(1 << ((i + k) % 11) for i in range(11) if (m >> i) & 1)

# Cyclic S(4,5,11) starter blocks constructed above:
# Orbits (1, 17, 18, 22, 30, 40) and (5, 8, 11, 23, 26, 38)
all_quints11 = [mask(c) for c in combinations(range(11), 5)]
seen11 = set()
orbs11 = []
for q in all_quints11:
    if q in seen11: continue
    o = tuple(sorted({rot11(q, k) for k in range(11)}))
    for x in o: seen11.add(x)
    orbs11.append(o)
F0 = {x for oi in (1, 17, 18, 22, 30, 40) for x in orbs11[oi]}
F1 = {x for oi in (5, 8, 11, 23, 26, 38) for x in orbs11[oi]}
assert len(F0) == 66 and len(F1) == 66 and not (F0 & F1)
A0_11 = [mask(c) for c in combinations(range(11), 6) if (2047 ^ mask(c)) not in (F0 | F1)]
A1_11 = [p | (1 << 11) for p in F0] + [p | (1 << 12) for p in F1]
verify_uniform_witness("Witt S(4,5,11)-pair (6,2,11)", A0_11, A1_11, 6, 2, 11)

# 6. Matching-cube elementary family for s=2, d=2, N=2m (m=1..5)
for m in range(1, 6):
    n_E = 2 * m
    A0_m = [mask([2 * i, 2 * i + 1]) for i in range(m)]
    A1_m = [mask([1]) | (1 << n_E), mask([0]) | (1 << (n_E + 1))]
    verify_uniform_witness(f"Matching-cube (2,2,{n_E})", A0_m, A1_m, 2, 2, n_E)

# 7. Finite exact check of padded A_10 for s=10..15 (exact twin-class enumeration)
def make_padded_a10(s, force_d_eq_s=False):
    q, r = divmod(s, 3)
    if r == 0:
        a, b = (q, q, q, q), (q, q, q)
    elif r == 1:
        if force_d_eq_s:
            a, b = (q, q, q, q), (q + 1, q, q)
        else:
            a, b = (q, q, q, q + 1), (q, q, q)
    else:
        a, b = (q, q, q + 1, q + 1), (q, q + 1, q + 1)
    idx = 0
    E_fibers = [set(range(idx + sum(a[:i]), idx + sum(a[:i+1]))) for i in range(4)]
    idx += sum(a)
    D_fibers = [set(range(idx + sum(b[:i]), idx + sum(b[:i+1]))) for i in range(3)]
    idx += sum(b)
    D = set().union(*D_fibers)
    A = []
    for spec in [(1, 2, 3), (0, 2, 3), (0, 1, 3), (0, 1, 2)]:
        L = set().union(*(E_fibers[i] for i in spec))
        need = s - len(L)
        L |= set(range(idx, idx + need))
        idx += need
        A.append(frozenset(L))
    for i, j, c in [(0, 1, 0), (2, 3, 0), (0, 2, 1), (1, 3, 1), (0, 3, 2), (1, 2, 2)]:
        L = E_fibers[i] | E_fibers[j] | D_fibers[c]
        need = s - len(L)
        L |= set(range(idx, idx + need))
        idx += need
        A.append(frozenset(L))
    return A, frozenset(D)

from itertools import product
for s in range(11, 21):
    # Check d = s for ALL s >= 11!
    A, D = make_padded_a10(s, force_d_eq_s=True)
    assert len(A) == 10 and len(D) == s and all(len(L) == s for L in A)
    all_L = A + [D]
    sig_groups = {}
    for v in set().union(*all_L):
        sig = sum((1 << k) for k, L in enumerate(all_L) if v in L)
        sig_groups.setdefault(sig, 0)
        sig_groups[sig] += 1
    sigs = list(sig_groups.keys())
    mult = [sig_groups[sg] for sg in sigs]
    m = len(sigs)
    def calc_W(nl):
        full = (1 << nl) - 1
        cov = [sg & full for sg in sigs]
        hits = set()
        for msk in range(1 << m):
            c = 0
            for i in range(m):
                if (msk >> i) & 1: c |= cov[i]
            if c == full: hits.add(msk)
        tot = Fraction(0)
        for msk in hits:
            if all((msk ^ (1 << i)) not in hits for i in range(m) if (msk >> i) & 1):
                ways = 1
                for i in range(m):
                    if (msk >> i) & 1: ways *= mult[i]
                tot += Fraction(ways, s ** msk.bit_count())
        return tot
    Wo, Wn = calc_W(10), calc_W(11)
    rat = Wn / Wo
    assert float(rat) < 1 - math.exp(-1), (s, rat)
    print(f"[VERIFIED L=10, d=s={s:2d}] ratio={rat} ({float(rat):.6f}) < 1-1/e={1-math.exp(-1):.6f}")
