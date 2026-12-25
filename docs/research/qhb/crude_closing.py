"""Checks for the closing argument, qhb_crude_route.md Section 7.

All logs and square roots are taken with Python's decimal module at 60 digits (correctly rounded),
and a slack of 1e-40 is added to every upper bound.  Usage: python3 crude_closing.py [T0]

1. Phi_inf(x) <= M on [0, 2], by splitting into K intervals [a, b] and using
   Phi_inf(x) <= dec(a) + inc(b) (dec: the terms decreasing in x, inc: the increasing ones).
2. eps(T0) = 7.367 / T0 (the sum of the five error terms, each computed separately).
3. G4(T0), G5(T0): upper bounds for E4(4), E4(5) at n = 6t - 1 valid for every t >= T0.
4. Sanity (floating point): E4(s) >= the exact ratio V B / L^2, t <= 25, n = 6t - 1 .. 6t + 9.
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction as Fr
from math import comb, log, sqrt, lgamma
import sys

getcontext().prec = 60
SLACK = D(10) ** -40


def ln(x):
    return D(x).ln()


def sq(x):
    return D(x).sqrt()


def q_inf(x):
    return (1 - x / 2) / (3 * (5 - x))


def dec(x):
    q = q_inf(x)
    return 2 * ln((5 - x) / (6 - x)) + ln(q) + 2 * ln(1 + sq(q))


def inc(x):
    return x / (5 - x) - 4 * ln((14 - 5 * x) / (18 - 5 * x))


def max_phi_inf(K=4000):
    c = 2 * ln(2)
    best = None
    for i in range(K):
        a, b = D(2) * i / K, D(2) * (i + 1) / K
        u = c + dec(a) + inc(b) + SLACK
        best = u if best is None or u > best else best
    return best


def eps(T0):
    t = D(T0)
    terms = [1 / (12 * t), 2 / (3 * t), D(4) / (9 * t), sq(D(1) / 15) * 2 / (3 * t), 6 / t]
    return sum(terms) + SLACK


def G4(T0):
    t = D(T0)
    f = (6 * t - 1) / (5 * t - 1) * D(15) / 14          # n/(n-t), rho0/(rho0-1), worst at T0
    f *= (D(5) / 6) ** 3                                 # c, each factor <= 5/6
    f *= (15 * t - 12) / (14 * t - 12)                   # rho/(rho-1), worst at T0
    f *= 16 * t * (t - 1) / (9 * (5 * t - 4) ** 2)       # 2^4 F(2), worst at T0
    f *= (1 + sq(D(1) / 15)) ** 4                        # q~ <= 1/15
    for sg in (1, 2, 3):                                 # Lambda, worst at T0
        f /= ((14 * t - 1 - 5 * sg) / (18 * t - 1 - 5 * sg)) ** 2
    return f + SLACK


def G5(T0):
    t = D(T0)
    f = (6 * t - 1) / (5 * t - 1) * D(15) / 14
    f *= (D(5) / 6) ** 4
    f *= 15 * (t - 1) / (14 * t - 15)
    f *= 32 * t / (D(15) ** D('2.5') * (t - 1))          # 2^5 F(5/2) via Wendel, worst at T0
    f *= (1 + sq(D(1) / 15)) ** 5
    for sg in (1, 2, 3, 4):
        f /= ((14 * t - 1 - 5 * sg) / (18 * t - 1 - 5 * sg)) ** 2
    return f + SLACK


def logE4(n, t, s):
    rn = 3 * (n - t + 1) / t
    N = n - s
    R = 3 * (N - t + 1)
    rho = R / t
    qt = (t - s / 2 + 1) / R
    la = log(n / (n - t)) + log(rn / (rn - 1))
    lc = sum(log(1 - t / (n - 1 - i)) for i in range(s - 1))
    lf = lgamma(t + 1) - lgamma(t - s / 2 + 1) - (s / 2) * log(R)
    lLam = sum(log(1 - 4 * t / (3 * n - 5 * sg + 2)) for sg in range(1, s))
    return la + lc + log(rho / (rho - 1)) + s * log(2) + lf + s * log(1 + sqrt(qt)) - 2 * lLam


def sanity():
    bad = 0
    for t in range(2, 26):
        for n in range(6 * t - 1, 6 * t + 10):
            V = sum(3 ** i * comb(n, i) for i in range(t + 1))
            for s in range(4, 2 * t + 1):
                L = sum((-1) ** m * comb(s - 1, m) * 3 ** (t - m) * comb(n - s, t - m)
                        for m in range(t + 1))
                B = sum(comb(n - s, j) * comb(s, r) * 2 ** s * 3 ** j
                        for j in range(t + 1) for r in range(s + 1) if s + r + 2 * j <= 2 * t)
                if log(V * B / L ** 2) > logE4(n, t, s) + 1e-9:
                    bad += 1
    return bad


if __name__ == "__main__":
    T0 = int(sys.argv[1]) if len(sys.argv) > 1 else 101
    M = max_phi_inf()
    e = eps(T0)
    print("max Phi_inf upper bound:", round(float(M), 6))
    print("eps(T0) for T0 = %d:" % T0, round(float(e), 6), " M + eps < 0:", M + e < 0)
    print("G4(T0) = %.6f, G5(T0) = %.6f, both < 1: %s"
          % (G4(T0), G5(T0), G4(T0) < 1 and G5(T0) < 1))
    print("sanity violations (E4 below the exact ratio):", sanity())
