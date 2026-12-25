"""Checks of the steps of the proof of the wS family (rains_w_family.md, "The wS family"), exact.

wS_j (claimed) = (wB_0/2) C(t-1,k)/C(3t-1,k) for j = 2k, (wB_0/2) 3k (t-1)_k/((3t-1)(3t-2)_k) for j = 2k+1.
(a) sum_j wS_j K_j(i) = kappa (2t-1)! [z^{2t-1}] P_S(z) (1+3z)^{n-i} (1-z)^{i-2t-1} (1+z)^{-2t-1}
(b)                    = -kappa (2t-1)! 2^{6t-5} [s^{2t-1}] R_S(s) (1+s)^{i-2t-1} (2+s)^{-2t-1}
(c)                    = h(i) = (Dp(i) - Dm(i))/2,   with kappa = 2^{-4t+2},
and (d) wS_j agrees with the Krawtchouk transform 4^{-n} sum_i h(i) K_i(j).
Usage: python3 rains_ws_proof_check.py tmax
"""
import sys
from fractions import Fraction as Fr
from math import comb, prod, factorial as f
import sympy as sp
from rains_closed_form import kraw_table

z, s = sp.symbols('z s')


def coeff(expr, var, k):
    return sp.series(expr, var, 0, k + 1).removeO().coeff(var, k)


def falling(x, k):
    return prod(x - a for a in range(k))


def check(t):
    n = 6 * t - 2
    K = kraw_table(n)
    wB0 = Fr(2 ** (2 * t - 1) * 2 * t * f(3 * t - 1), f(t) * 2 ** (n - 1))
    wS = [Fr(0)] * (n + 1)
    for k in range(t):
        wS[2 * k] = wB0 / 2 * Fr(comb(t - 1, k), comb(3 * t - 1, k))
        wS[2 * k + 1] = wB0 / 2 * Fr(3 * k * falling(t - 1, k), (3 * t - 1) * falling(3 * t - 2, k))
    PS = 3 * (t - 1) + 2 * t * z - 3 * (3 * t - 1) * z ** 2
    D = 4 + 3 * s
    RS = sp.expand(PS.subs(z, -s / D) * D ** 2)
    kappa = sp.Rational(1, 2 ** (4 * t - 2))
    ok = True
    for i in range(n + 1):
        lhs = sum(wS[j] * K[j][i] for j in range(n + 1))
        A = kappa * f(2 * t - 1) * coeff(PS * (1 + 3 * z) ** (n - i) * (1 - z) ** (i - 2 * t - 1)
                                         * (1 + z) ** (-2 * t - 1), z, 2 * t - 1)
        B = -kappa * f(2 * t - 1) * 2 ** (6 * t - 5) * coeff(
            RS * (1 + s) ** (i - 2 * t - 1) * (2 + s) ** (-2 * t - 1), s, 2 * t - 1)
        Dm = (2 * i - 5 * t) * prod(i - 2 * k for k in range(t + 1, 3 * t))
        Dp = (2 * i - 15 * t + 8) * prod(i - 2 * k - 1 for k in range(t, 3 * t - 1))
        ok &= sp.Rational(lhs.numerator, lhs.denominator) == A == B == sp.Rational(Dp - Dm, 2)
    h = [Fr(prod(i - 2 * k - 1 for k in range(t, 3 * t - 1)) * (2 * i - 15 * t + 8)
            - (2 * i - 5 * t) * prod(i - 2 * k for k in range(t + 1, 3 * t)), 2) for i in range(n + 1)]
    ok &= all(sum(h[i] * K[i][j] for i in range(n + 1)) / 4 ** n == wS[j] for j in range(n + 1))
    return ok


if __name__ == "__main__":
    for t in range(1, int(sys.argv[1]) + 1):
        print(t, check(t), flush=True)
