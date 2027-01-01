"""Exact rational checks for the Lean-facing E t n s (qhb_crude_route.md, Section 13).

E is a rational function of naturals (no sqrt, no Gamma), so everything here is exact
(Python Fraction).  Checks:
  (a) E t n0 s < 1 for 4 <= t <= 59, 4 <= s <= 2t, n0 = 6t - 1;
  (b) Step 1: E t (n+1) s <= E t n s for 4 <= s <= 2t, n0 <= n < n0 + 40, 1 <= t <= 30;
  (c) R(s) = V B / L^2 <= E t n s for t <= 14, n0 <= n < n0 + 6, 1 <= s <= 2t.
Usage: python3 crude_E_exact.py
"""
from fractions import Fraction as Fr
from math import comb, perm


def w(N, k):
    return 3 ** k * comb(N, k)


def E(t, n, s):
    N = n - s
    R = 3 * (N - t + 1)
    rho = Fr(R, t)
    rho0 = Fr(3 * (n - t + 1), t)
    if s % 2 == 0:
        m = s // 2
        q = Fr(t - m, R)
        P = sum(comb(s + 1, 2 * j) * q ** j for j in range(m + 1))
        F = Fr(perm(t, m), R ** m)                      # t.descFactorial m / R^m
    else:
        m = (s - 1) // 2
        q = Fr(t - m - 1, R)
        P = sum(comb(s + 1, 2 * j + 1) * q ** j for j in range(m + 1))
        F = Fr(perm(t, m + 1), R ** (m + 1))
    Bb = 2 ** s * w(N, t) * rho / (rho - 1) * F * P
    Lam = Fr(1)
    for sg in range(1, s):
        Lam *= 1 - Fr(4 * t, 3 * n - 5 * sg + 2)
    return w(n, t) * rho0 / (rho0 - 1) * Bb / (w(n - 1, t) * Lam) ** 2


if __name__ == "__main__":
    worst = max(E(t, 6 * t - 1, s) for t in range(4, 60) for s in range(4, 2 * t + 1))
    print("(a) max E at n0, 4<=t<=59, s>=4: %.6f  (< 1: %s)" % (float(worst), worst < 1))
    bad = [(t, n, s) for t in range(1, 31) for s in range(4, 2 * t + 1)
           for n in range(6 * t - 1, 6 * t + 39) if E(t, n + 1, s) > E(t, n, s)]
    print("(b) Step 1 violations:", bad[:5], len(bad))
    bad = 0
    for t in range(1, 15):
        for n in range(6 * t - 1, 6 * t + 5):
            V = sum(w(n, i) for i in range(t + 1))
            for s in range(1, 2 * t + 1):
                L = sum((-1) ** m * comb(s - 1, m) * w(n - s, t - m) for m in range(t + 1))
                B = sum(comb(n - s, j) * comb(s, r) * 2 ** s * 3 ** j
                        for j in range(t + 1) for r in range(s + 1) if s + r + 2 * j <= 2 * t)
                if Fr(V * B, L * L) > E(t, n, s):
                    bad += 1
    print("(c) violations of R <= E:", bad)
