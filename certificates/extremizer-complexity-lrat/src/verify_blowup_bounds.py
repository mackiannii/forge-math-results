#!/usr/bin/env python3
"""Verify asymptotic bounded-L Conjecture 8.3 blowup ratios R(s0, d0, t)
and finite padded width_four(d=3) witnesses.
"""
import math
from fractions import Fraction


def R(s0: int, d0: int, t: float) -> float:
    return t - (s0 * (d0 - 1)) / (d0 * (s0 + d0 - 1)) * (t ** 2)


if __name__ == "__main__":
    # 1. Padded A10 (s0=3, d0=3, L=10): t - (2/5) t^2 < 1 - e^{-t}
    for t_int in range(72, 101):
        t = t_int / 100.0
        r = R(3, 3, t)
        exp_b = 1.0 - math.exp(-t)
        assert r < exp_b, (t, r, exp_b)
    # Find crossover near 0.710
    lo, hi = 0.70, 0.72
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if R(3, 3, mid) < 1.0 - math.exp(-mid):
            hi = mid
        else:
            lo = mid
    print(f"[A10 L=10] R(3,3,t) = t - (2/5)t^2 < 1-e^(-t) for t in ({hi:.6f}, 1]")

    # 2. Padded width_four(d=3) (s0=4, d0=3, L=2580): t - (4/9) t^2 < 1 - e^{-t}
    for t_int in range(37, 76):
        t = t_int / 100.0
        r = R(4, 3, t)
        exp_b = 1.0 - math.exp(-t)
        assert r < exp_b, (t, r, exp_b)
    lo, hi = 0.35, 0.38
    for _ in range(60):
        mid = 0.5 * (lo + hi)
        if R(4, 3, mid) < 1.0 - math.exp(-mid):
            hi = mid
        else:
            lo = mid
    print(f"[width_four(d=3) L=2580] R(4,3,t) = t - (4/9)t^2 < 1-e^(-t) for t in ({hi:.6f}, 0.75]")

    # 3. Padded (6, 3) base (GKLO sharp): t - (1/2) t^2 < 1 - e^{-t} for ALL t in (0, 0.5]!
    # Note: e^{-t} = 1 - t + t^2/2 - t^3/6 + ... => 1 - e^{-t} = t - t^2/2 + t^3/6 - ... > t - t^2/2 for all t > 0!
    for t_int in range(1, 51):
        t = t_int / 100.0
        assert R(6, 3, t) < 1.0 - math.exp(-t)
    print(f"[GKLO (6,3) L=O(1)] R(6,3,t) = t - (1/2)t^2 < 1-e^(-t) for ALL t in (0, 0.5]!")
    print(f"[GKLO (7,3) L=O(1)] coeff = {Fraction(7*2, 3*9)} > 1/2 (Omega(t^2) strict gap!)")
