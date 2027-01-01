"""Checks for docs/research/quantum-hamming/qhb_crude_route.md.

1. The three-term recurrence of P_k = [z^k] (1+3z)^a (1-z)^b (exact, small a, b, k).
2. The bound u_s <= t / (3n - 5s + 2) (Lemma 3), exactly, for t <= 24 and 6t-1 <= n < 6t+40.
3. The bases s = 1, 2, 3 (Lemma 4): the closed-form bounds in rho.
4. Floating point only: max over 4 <= s <= 2t of min(E_A, E_B) (Lemma 5, 6), the Chernoff
   parameter y chosen on a grid.  Usage: python3 crude_bounds.py [tmin tmax]
"""
from math import comb, log, sqrt
from fractions import Fraction as Fr
import sys


def P(a, b, k):
    if k < 0:
        return 0
    return sum(3 ** (k - m) * comb(a, k - m) * (-1) ** m * comb(b, m) for m in range(k + 1))


def L(t, n, s):
    return P(n - s, s - 1, t)


def check_recurrence():
    return all((k + 1) * P(a, b, k + 1) == (3 * a - b - 2 * k) * P(a, b, k)
               - 3 * (a + b - k + 1) * P(a, b, k - 1)
               for a in range(15) for b in range(10) for k in range(12))


def check_u(tmax=24):
    bad = 0
    for t in range(1, tmax + 1):
        for n in range(6 * t - 1, 6 * t + 40):
            for s in range(1, 2 * t + 1):
                Ls, M = L(t, n, s), P(n - 1 - s, s - 1, t - 1)
                if not (Ls > 0 and Fr(M, Ls) <= Fr(t, 3 * n - 5 * s + 2)):
                    bad += 1
    return bad


def lgw(t, N):
    return t * log(3) + log(comb(N, t))


def logE(n, t, s):
    rn = 3 * (n - t + 1) / t
    N = n - s
    r = 3 * (N - t + 1) / t
    lV = lgw(t, n) + log(rn / (rn - 1))
    lL = lgw(t, n - 1) + sum(log(1 - 4 * t / (3 * n - 5 * sg + 2)) for sg in range(1, s))
    g = 2 * (1 + r ** -0.5) / sqrt(r)
    lA = lgw(t, N) + log(r / (r - 1)) + s * log(g)
    lB = min(s * log(2) + (s - 2 * t) * log(y) + s * log(1 + y) + N * log(1 + 3 * y * y)
             for y in [i / 1000 for i in range(1, 1001)])
    return lV + lA - 2 * lL, lV + lB - 2 * lL


if __name__ == "__main__":
    print("recurrence:", check_recurrence())
    print("u-bound violations (t <= 24):", check_u())
    f2 = lambda r: 4 * (r + 3) ** 3 / (r - 1) ** 4
    f3 = lambda r: 32 * (r + 3) ** 3 * (r + 1) / (r ** 2 * (r - 1) ** 2 * (r - 2) ** 2)
    print("base s=2 at rho=12: %.4f; base s=3 at rho=12: %.4f" % (f2(12), f3(12)))
    lo, hi = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) == 3 else (30, 60)
    for t in range(lo, hi + 1):
        n = 6 * t - 1
        m = max((min(logE(n, t, s)), s) for s in range(4, 2 * t + 1))
        print(t, "max_s log min(E_A, E_B) at n = 6t-1: %.3f (s = %d)" % m)
