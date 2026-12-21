#!/usr/bin/env python3
"""The prime-gap triangle: consecutive gaps as the legs of a right triangle.

Plot the primes as the y-value of a step function. Each jump has vertical leg
g_n = p_{n+1} - p_n, and the plateau to the next prime has horizontal leg
g_{n+1}. The hypotenuse is the trace to the next prime's end, with angle
arctan(g_n / g_{n+1}).

Run: python3 scripts/prime-gap-triangles.py
"""

import math
from collections import Counter

N = 20_000_000


def primes_below(n):
    sieve = bytearray([1]) * n
    sieve[0] = sieve[1] = 0
    for i in range(2, int(n**0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = bytearray(len(range(i * i, n, i)))
    return [i for i in range(n) if sieve[i]]


def stats(name, vals):
    v = sorted(vals)
    n = len(v)
    q = lambda p: v[min(n - 1, int(p * n))]
    print(f"{name:34s} mean {sum(v) / n:7.2f}  med {q(.5):7.2f}  "
          f"q10 {q(.1):6.2f}  q90 {q(.9):6.2f}")


def angles_by_measure(P):
    """Angle of each triangle when x is measured by index, naturally, log, p^2,
    and by index normalized by the expected gap log p."""
    idx, nat, logu, sq, norm = [], [], [], [], []
    for i in range(1, len(P) - 2):
        g = P[i + 1] - P[i]
        idx.append(math.degrees(math.atan2(g, 1)))
        nat.append(math.degrees(math.atan2(g, P[i + 2] - P[i + 1])))
        logu.append(math.degrees(math.atan2(g, math.log(P[i + 2]) - math.log(P[i + 1]))))
        sq.append(math.degrees(math.atan2(g, P[i + 2] ** 2 - P[i + 1] ** 2)))
        norm.append(math.degrees(math.atan2(g, math.log(P[i + 1]))))
    print(f"\nangles (degrees), {len(idx)} triangles")
    stats("x = index (unit steps)", idx)
    stats("x = natural", nat)
    stats("x = log", logu)
    stats("x = p^2", sq)
    stats("x = index, gap/log p (normalized)", norm)


def median_convergence(P):
    """Median gap against the mean gap and log p, as the range grows."""
    print("\ncutoff      #gaps   mean gap  log p   med gap  med/mean  med/logp"
          "  atan(med/mean)  atan(med/logp)")
    for cut in [10**4, 10**5, 10**6, 10**7, N]:
        G = sorted(P[i + 1] - P[i] for i in range(len(P) - 1) if P[i + 1] < cut)
        n = len(G)
        mean = sum(G) / n
        med = G[n // 2]
        lp = math.log(cut)
        print(f"{cut:9d} {n:8d} {mean:8.2f} {lp:7.2f} {med:8.2f} {med / mean:8.3f}"
              f"  {med / lp:8.3f}   {math.degrees(math.atan(med / mean)):8.2f}"
              f"      {math.degrees(math.atan(med / lp)):8.2f}")
    print("\nHardy-Littlewood exponential: med/mean = log 2 = %.3f -> %.2f deg"
          % (math.log(2), math.degrees(math.atan(math.log(2)))))
    print("uniform gaps:                 med/mean = 1     -> 45 deg")


def singular_series(C, n, mean):
    """Empirical gap frequencies against the exponential, and the singular
    series factor prod_{p|g, p odd} (p-1)/(p-2)."""
    def sing(g):
        r = 1.0
        for p in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31]:
            if g % p == 0:
                r *= (p - 1) / (p - 2)
        return r

    print("\n g   count   empirical/exponential   singular-series factor")
    for g in range(2, 32, 2):
        emp = C[g] / n
        expn = (1 / mean) * math.exp(-g / mean)
        print(f"{g:3d} {C[g]:7d}   {emp / expn:8.3f}              {sing(g):6.3f}")


def main():
    P = primes_below(N)
    angles_by_measure(P)
    median_convergence(P)
    G = [P[i + 1] - P[i] for i in range(len(P) - 1)]
    singular_series(Counter(G), len(G), sum(G) / len(G))


if __name__ == "__main__":
    main()
