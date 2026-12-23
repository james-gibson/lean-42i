#!/usr/bin/env python3
"""Quick endpoint-only test of the Perron cpow angle and alignment.

For x > 0, x != 1, shifting s by 2*pi*i/log(x) is one full turn of the
Perron weight x^s.  A half turn (pi*i/log x) negates the weight, so if only
the *alignment* (unoriented line, angle mod pi) is kept, half turns are
invisible as well.

This test evaluates only the first and last weights and uses the endpoint
exponents to recover the exact linear unwrapped phase.  It reports crossings
of angle zero (mod 2*pi) and of alignment zero (mod pi).  Keeping only endpoint
weights projected to alignment loses the sign at alignment 0: theta = 0 and
theta = pi are the same alignment, and one bit of orientation is lost.

Run: python3 scripts/cpow-angle-change.py
"""
import cmath
import math


def weight(x: float, s: complex) -> complex:
    return cmath.exp(s * math.log(x))


def wrapped_angle(z: complex) -> float:
    return cmath.phase(z)


def count_crossings(theta0: float, theta1: float, period: float) -> int:
    """Count interior crossings of period*Z by the linear unwrapped angle."""
    if theta0 == theta1:
        return 0
    lo, hi = sorted((theta0, theta1))
    k_min = math.floor(lo / period) + 1
    k_max = math.ceil(hi / period) - 1
    return max(0, k_max - k_min + 1)


def endpoint_only(x: float, s0: complex, turns: float):
    """Return only endpoint data for the run; no intermediate weights."""
    logx = math.log(x)
    step = 2j * math.pi / logx
    s1 = s0 + turns * step
    first = weight(x, s0)
    last = weight(x, s1)
    theta0 = logx * s0.imag
    theta1 = logx * s1.imag
    return {
        "first": first,
        "last": last,
        "theta0": theta0,
        "theta1": theta1,
        "wrapped_delta": wrapped_angle(last / first),
        "zero_crossings": count_crossings(theta0, theta1, 2 * math.pi),
        "alignment_crossings": count_crossings(theta0, theta1, math.pi),
        "alignment": theta1 % math.pi,
        "sign": 1 if math.cos(theta1) >= 0 else -1,
    }


def main() -> None:
    print("Endpoint-only Perron cpow angle / alignment test")
    print("(intermediate weights are never evaluated or stored)\n")

    s0 = 0.25 + 14.0j

    for x in (1.5, 2.0, 10.0):
        r0 = endpoint_only(x, s0, 0.0)
        print(
            f"x = {x}  start angle={math.degrees(r0['theta0']):>8.3f} deg  "
            f"start alignment={math.degrees(r0['alignment']):>7.3f} deg"
        )
        for turns in (0.25, 0.5, 1.0, 3.0, 8.0):
            r = endpoint_only(x, s0, turns)
            rel_err = abs(r["last"] - r["first"]) / abs(r["first"])
            expected = cmath.phase(cmath.exp(2j * math.pi * turns))
            print(
                f"  turns={turns:>4}: rel_err={rel_err:.2e}  "
                f"wrapped_delta={math.degrees(r['wrapped_delta']):>8.3f} deg  "
                f"expected={math.degrees(expected):>8.3f} deg  "
                f"angle-crossings={r['zero_crossings']}  "
                f"alignment-crossings={r['alignment_crossings']}  "
                f"final-alignment={math.degrees(r['alignment']):>7.3f} deg  "
                f"branch-sign={r['sign']:+d}"
            )
        print()


if __name__ == "__main__":
    main()
