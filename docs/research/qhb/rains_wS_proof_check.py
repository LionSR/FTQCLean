"""Checks for the proof of the shadow weights wS of the Rains certificate (qhb_crude_route.md,
Section 12 (8)).  Needs sympy.

1. u_j := 2^(n-1) wS_j equals the closed form
     u_{2k} = 2^(2t-1) (3t-1-k)!/(t-1-k)!,  u_{2k+1} = 2^(2t-1) 3k (3t-2-k)!/(t-1-k)!
   (k <= t-1), and 0 otherwise; exact, t <= 20.
2. The series sum_l l C(2t-1+l, l) x^l = 2t x (1-x)^(-2t-1) and
   sum_l (t-1-l) C(2t-1+l, l) x^l = ((t-1) - (3t-1) x)(1-x)^(-2t-1); exact, t <= 8, 12 terms.
3. The cubic identity R_u(s) = 4 (Qp(s) - Qm(s)), symbolic in s and t.
"""
import sys, os
from fractions import Fraction as Fr
from math import comb, prod, factorial
import sympy as sp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rains_closed_form import kraw_table


def u_closed(t, j):
    k, odd = divmod(j, 2)
    if k > t - 1:
        return 0
    if not odd:
        return 2 ** (2 * t - 1) * factorial(3 * t - 1 - k) // factorial(t - 1 - k)
    return 2 ** (2 * t - 1) * 3 * k * factorial(3 * t - 2 - k) // factorial(t - 1 - k)


def check1(t):
    n = 6 * t - 2
    K = kraw_table(n)
    Dm = [(2 * i - 5 * t) * prod(i - 2 * k for k in range(t + 1, 3 * t)) for i in range(n + 1)]
    Dp = [(2 * i - 15 * t + 8) * prod(i - 2 * k - 1 for k in range(t, 3 * t - 1))
          for i in range(n + 1)]
    h = [Fr(Dp[i] - Dm[i], 2) for i in range(n + 1)]
    wS = [sum(h[i] * K[i][j] for i in range(n + 1)) / 4 ** n for j in range(n + 1)]
    return all(2 ** (n - 1) * wS[j] == u_closed(t, j) for j in range(n + 1))


def check2():
    x = sp.symbols('x')
    ok = True
    for tv in range(1, 9):
        A = sum(L * sp.binomial(2 * tv - 1 + L, L) * x ** L for L in range(12))
        B = sp.series(2 * tv * x * (1 - x) ** (-2 * tv - 1), x, 0, 12).removeO()
        C = sum((tv - 1 - L) * sp.binomial(2 * tv - 1 + L, L) * x ** L for L in range(12))
        D = sp.series(((tv - 1) - (3 * tv - 1) * x) * (1 - x) ** (-2 * tv - 1), x, 0, 12).removeO()
        ok &= sp.expand(A - B) == 0 and sp.expand(C - D) == 0
    return ok


def check3():
    s, t, z = sp.symbols('s t z')
    u = s * (2 + s)
    Qm = -2 * (u - 4 * t * (1 + s) ** 2) + (2 - t) * u
    Qp = (1 + s) * (-2 * (u - 4 * t * (1 + s) ** 2) + (8 - 11 * t) * u)
    Pu = 2 * t * z ** 2 + 3 * (t - 1) * z - 3 * (3 * t - 1) * z ** 3
    Ru = sp.expand(sp.cancel(Pu.subs(z, -s / (4 + 3 * s)) * (4 + 3 * s) ** 3))
    P = t * (1 + z ** 2) + (5 * t - 3) * z - (3 * t - 3) * z ** 3        # the w family's cubic
    R = sp.expand(sp.cancel(P.subs(z, -s / (4 + 3 * s)) * (4 + 3 * s) ** 3))
    return sp.expand(Ru - 4 * (Qp - Qm)) == 0, sp.expand(R - 4 * (Qp + Qm)) == 0, Ru


if __name__ == "__main__":
    print("1. u_j closed form, t <= 20:", all(check1(t) for t in range(1, 21)))
    print("2. binomial series:", check2())
    a, b, Ru = check3()
    print("3. R_u = 4 (Qp - Qm):", a, "  (and the w family's R = 4 (Qp + Qm):", b, ")")
    print("   R_u =", Ru)
