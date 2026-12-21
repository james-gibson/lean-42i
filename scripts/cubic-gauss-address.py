#!/usr/bin/env python3
"""The 42i address of normalized cubic Gauss sums.

Source: Dunn-Radziwill, "Bias in cubic Gauss sums: Patterson's conjecture",
Ann. of Math. 200 (2024), no. 3, 967-1057 (conditional on GRH for Hecke
L-functions over Q(omega); built on Kubota's metaplectic forms).

For p = 1 (mod 3) the normalized cubic Gauss sum is

    g_p = S_p / (2 sqrt p),      S_p = sum_{x mod p} exp(2 pi i x^3 / p),

so g_p = cos(2 pi theta_p). Read as a point of the unit circle, its 42i
address (Wobble, |im|) is (|g_p - 1/2|, sqrt(1 - g_p^2)).

Usage:  python3 scripts/cubic-gauss-address.py [N]

Prints the Kummer interval counts I1:I2:I3 (I1 = [1/2,1], I2 = [-1/2,1/2),
I3 = [-1,-1/2)), the mean of g_p with its standard error, the mean address
coordinate, and the fraction with |g_p| > 1/2.

Baseline under equidistribution of theta: mean Wobble
= integral_{-1}^{1} |x - 1/2| / (pi sqrt(1 - x^2)) dx = 0.7181...,
fraction |g| > 1/2 = 2/3, mean g = 0.

Measured (recorded in docs/plans/research-tasks.md): the bias keeps its
sign (mean g > 0) but decays in relative size as N grows, so Kummer's
3:2:1 is a finite-X impression, not the asymptotic ratio.
"""
import cmath
import math
import statistics
import sys


def primes_one_mod_three(n):
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return [p for p in range(2, n + 1) if sieve[p] and p % 3 == 1]


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 6000
    g = []
    two_pi = 2 * math.pi
    for p in primes_one_mod_three(n):
        tab = [cmath.exp(1j * two_pi * k / p) for k in range(p)]
        s = tab[0]
        for x in range(1, p):
            s += tab[(x * x % p) * x % p]
        g.append(s.real / (2 * math.sqrt(p)))
    print("N:", n, "primes:", len(g))
    i1 = sum(1 for x in g if 0.5 <= x <= 1)
    i2 = sum(1 for x in g if -0.5 <= x < 0.5)
    i3 = sum(1 for x in g if -1 <= x < -0.5)
    print("I1,I2,I3:", i1, i2, i3, "ratios:", round(i1 / i3, 3), round(i2 / i3, 3))
    m = statistics.mean(g)
    se = statistics.stdev(g) / math.sqrt(len(g))
    print("mean g:", m, "+-", se)
    print("mean Wobble:", statistics.mean(abs(x - 0.5) for x in g), "(baseline 0.7181)")
    print("frac |g|>1/2:", sum(1 for x in g if abs(x) > 0.5) / len(g), "(baseline 0.6667)")


if __name__ == "__main__":
    main()
