"""Checks of the steps of the proof of the w family (qhb_crude_route.md §12 (7)), exact.

(a) sum_j a_j K_j(i) = (2t-1)! [z^{2t}] P(z) (1+3z)^{n-i} (1-z)^{i-2t-1} (1+z)^{-2t-1}
(b)                  = (2t-1)! 2^{6t-5} [s^{2t}] R(s) (1+s)^{i-2t-1} (2+s)^{-2t-1}
(c) the identity  sum_j a_j K_j(i) = 2^{4t-3} (Dp(i) + Dm(i))  for 0 <= i <= n.
Usage: python3 rains_w_proof_check.py tmax
"""
import sys
from math import factorial as f, prod
import sympy as sp
from rains_closed_form import kraw_table

z, s = sp.symbols('z s')


def coeff(expr, var, k):
    return sp.series(expr, var, 0, k + 1).removeO().coeff(var, k)


def check(t):
    n = 6 * t - 2
    K = kraw_table(n)
    a = [0] * (n + 1)
    for m in range(t + 1):
        a[2 * m] = (2 * t - m) * f(3 * t - 1 - m) // f(t - m)
    for m in range(t):
        a[2 * m + 1] = (6 * t - 4 - m) * f(3 * t - 2 - m) // f(t - 1 - m)
    P = t * (1 + z ** 2) + (5 * t - 3) * z - (3 * t - 3) * z ** 3
    D = 4 + 3 * s
    R = t * D ** 3 + t * s ** 2 * D - (5 * t - 3) * s * D ** 2 + (3 * t - 3) * s ** 3
    ok = True
    for i in range(n + 1):
        lhs = sum(a[j] * K[j][i] for j in range(n + 1))
        A = f(2 * t - 1) * coeff(P * (1 + 3 * z) ** (n - i) * (1 - z) ** (i - 2 * t - 1)
                                 * (1 + z) ** (-2 * t - 1), z, 2 * t)
        B = f(2 * t - 1) * 2 ** (6 * t - 5) * coeff(R * (1 + s) ** (i - 2 * t - 1)
                                                   * (2 + s) ** (-2 * t - 1), s, 2 * t)
        Dm = (2 * i - 5 * t) * prod(i - 2 * k for k in range(t + 1, 3 * t))
        Dp = (2 * i - 15 * t + 8) * prod(i - 2 * k - 1 for k in range(t, 3 * t - 1))
        ok &= lhs == A == B == 2 ** (4 * t - 3) * (Dp + Dm)
    return ok


if __name__ == "__main__":
    for t in range(1, int(sys.argv[1]) + 1):
        print(t, check(t), flush=True)
