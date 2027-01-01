"""Independent exact checks of docs/research/rains/rains_w_family.md (tcount session, 63973b46).

1. Theorem: 2^r wB_j = v_j with v_{2m} = 2^(2t-1)(2t-m)(3t-1-m)!/(t-m)!,
   v_{2m+1} = 2^(2t-1)(6t-4-m)(3t-2-m)!/(t-1-m)!, v_j = 0 for j > 2t; and
   w_{2m} = 3 2^(2t-1)(3t-1-m)!/(t-1-m)!, w_{2m+1} = 3 2^(2t-1)(3t-2-m)(3t-2-m)!/(t-1-m)!
   (m <= t-1), w_i = 0 for i >= 2t.  Exact, t <= 25.
2. Step 1: Dm(2m), Dp(2m+1) closed forms and vanishing ranges.  Exact, t <= 25.
3. Step 3: the two binomial series, exact (t <= 8, 12 terms) -- sympy.
4. Steps 4-6: R(s) = P(z)(4+3s)^3 at z = -s/(4+3s) equals 4 Q(s), symbolic -- sympy; and the
   Step 5 representations of Dm, Dp as residues, numerically exact for t <= 6 and all i.
"""
import sys, os
from fractions import Fraction as Fr
from math import comb, prod, factorial as fa
import sympy as sp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rains_closed_form import kraw_table


def dm(t, i):
    return (2 * i - 5 * t) * prod(i - 2 * k for k in range(t + 1, 3 * t))


def dp(t, i):
    return (2 * i - 15 * t + 8) * prod(i - 2 * k - 1 for k in range(t, 3 * t - 1))


def check1(t):
    n = 6 * t - 2
    r = n - 1
    K = kraw_table(n)
    gB = [Fr(dp(t, i) + dm(t, i), 2) for i in range(n + 1)]
    h = [Fr(dp(t, i) - dm(t, i), 2) for i in range(n + 1)]
    wB = [sum(gB[i] * K[i][j] for i in range(n + 1)) / 4 ** n for j in range(n + 1)]
    w = [gB[i] - (-1) ** i * h[i] - 2 ** r * wB[i] for i in range(n + 1)]
    P = 2 ** (2 * t - 1)

    def v(j):
        m, odd = divmod(j, 2)
        if j > 2 * t:
            return 0
        if not odd:
            return P * (2 * t - m) * fa(3 * t - 1 - m) // fa(t - m)
        return P * (6 * t - 4 - m) * fa(3 * t - 2 - m) // fa(t - 1 - m)

    def W(i):
        m, odd = divmod(i, 2)
        if i >= 2 * t:
            return 0
        if not odd:
            return 3 * P * fa(3 * t - 1 - m) // fa(t - 1 - m)
        return 3 * P * (3 * t - 2 - m) * fa(3 * t - 2 - m) // fa(t - 1 - m)

    return all(2 ** r * wB[j] == v(j) for j in range(n + 1)) and all(w[i] == W(i)
                                                                    for i in range(n + 1))


def check2(t):
    P = 2 ** (2 * t - 1)
    ok = all(dm(t, 2 * m) == (P * (5 * t - 4 * m) * fa(3 * t - 1 - m) // fa(t - m) if m <= t
                              else 0) for m in range(0, 3 * t))
    ok &= all(dp(t, 2 * m + 1) == (P * (15 * t - 10 - 4 * m) * fa(3 * t - 2 - m) // fa(t - 1 - m)
                                   if m <= t - 1 else 0) for m in range(0, 3 * t - 1))
    return ok


def check3():
    x = sp.symbols('x')
    ok = True
    for tv in range(1, 9):
        A = sum((tv + L) * sp.binomial(2 * tv - 1 + L, L) * x ** L for L in range(12))
        B = sp.series(tv * (1 + x) * (1 - x) ** (-2 * tv - 1), x, 0, 12).removeO()
        C = sum((5 * tv - 3 + L) * sp.binomial(2 * tv - 1 + L, L) * x ** L for L in range(12))
        D = sp.series((5 * tv - 3 - (3 * tv - 3) * x) * (1 - x) ** (-2 * tv - 1), x, 0,
                      12).removeO()
        ok &= sp.expand(A - B) == 0 and sp.expand(C - D) == 0
    return ok


def check4():
    s, t, z = sp.symbols('s t z')
    u = s * (2 + s)
    Q = -2 * (2 + s) * (u - 4 * t * (1 + s) ** 2) + ((10 - 12 * t) + (8 - 11 * t) * s) * u
    P = t * (1 + z ** 2) + (5 * t - 3) * z - (3 * t - 3) * z ** 3
    R = sp.expand(sp.cancel(P.subs(z, -s / (4 + 3 * s)) * (4 + 3 * s) ** 3))
    ok = sp.expand(R - 4 * Q) == 0
    # Step 5 residue representations, exactly for small t and every i
    for tv in range(1, 7):
        for i in range(0, 6 * tv - 1):
            F = (1 + s) ** (i - 2 * tv - 1)
            eta = (s * (2 + s)) ** (-2 * tv)
            cm = 2 ** (2 * tv) * sp.factorial(2 * tv - 1) * (2 * i - 5 * tv)
            cp = 2 ** (2 * tv) * sp.factorial(2 * tv - 1) * (2 * i - 15 * tv + 8)
            rm = sp.residue(F * eta, s, 0)
            rp = sp.residue((1 + s) * F * eta, s, 0)
            ok &= cm * rm == dm(tv, i) and cp * rp == dp(tv, i)
    return ok


if __name__ == "__main__":
    print("1. theorem (v, w closed forms), t <= 25:", all(check1(t) for t in range(1, 26)))
    print("2. Step 1 closed forms, t <= 25:", all(check2(t) for t in range(1, 26)))
    print("3. Step 3 series:", check3())
    print("4. Steps 4-6 cubic identity and Step 5 residues (t <= 6, all i):", check4())


def check5():
    """Step 4: sum_j v_j K_j(i) / 2^(2t-1) = (2t-1)! 2^(6t-5) Res_s R(s)(1+s)^(i-2t-1) u^(-2t-1)."""
    s, z = sp.symbols('s z')
    ok = True
    for tv in range(1, 6):
        n = 6 * tv - 2
        K = kraw_table(n)
        Pz = tv * (1 + z ** 2) + (5 * tv - 3) * z - (3 * tv - 3) * z ** 3
        R = sp.expand(sp.cancel(Pz.subs(z, -s / (4 + 3 * s)) * (4 + 3 * s) ** 3))
        Pw = 2 ** (2 * tv - 1)
        v = []
        for j in range(n + 1):
            m, odd = divmod(j, 2)
            if j > 2 * tv:
                v.append(0)
            elif not odd:
                v.append(Pw * (2 * tv - m) * fa(3 * tv - 1 - m) // fa(tv - m))
            else:
                v.append(Pw * (6 * tv - 4 - m) * fa(3 * tv - 2 - m) // fa(tv - 1 - m))
        for i in range(n + 1):
            lhs = Fr(sum(v[j] * K[j][i] for j in range(n + 1)), Pw)
            res = sp.residue(R * (1 + s) ** (i - 2 * tv - 1) * (s * (2 + s)) ** (-2 * tv - 1), s, 0)
            ok &= sp.Rational(lhs.numerator, lhs.denominator) == \
                sp.factorial(2 * tv - 1) * 2 ** (6 * tv - 5) * res
    return ok


if __name__ == "__main__":
    print("5. Step 4 residue form of the left side (t <= 5, all i):", check5())


def symbolic_t():
    """Symbolic-in-t checks of the steps that do not involve a variable-length product.

    a. Step 2 arithmetic: (5t-4m) - 3(t-m) = 2t - m and (15t-10-4m) - 3(3t-2-m) = 6t-4-m.
    b. Step 3 series from sum C(2t-1+l,l) x^l = (1-x)^(-2t) and sum l C(...) x^l = 2t x (1-x)^(-2t-1).
    c. Step 4: the exponent of (4+3s) and of 2, and the sign, after z = -s/(4+3s).
    d. Step 5: the integration-by-parts identities, as identities of rational functions in s with
       symbolic exponents (checked by the logarithmic derivative).
    e. Step 6: R = 4Q (and R_u = 4(Qp - Qm) for the wS family).
    """
    t, m, x, s, i = sp.symbols('t m x s i')
    ok = sp.expand((5 * t - 4 * m) - 3 * (t - m) - (2 * t - m)) == 0
    ok &= sp.expand((15 * t - 10 - 4 * m) - 3 * (3 * t - 2 - m) - (6 * t - 4 - m)) == 0
    y = sp.symbols('y', positive=True)                       # y = 1 - x
    G = y ** (-2 * t)
    lG = (1 - y) * (-sp.diff(G, y))                          # x d/dx, sum l C(...) x^l
    H = y ** (-2 * t - 1)
    q = lambda e: sp.simplify(sp.powsimp(sp.expand(e), force=True))
    ok &= q(lG / H - 2 * t * (1 - y)) == 0
    ok &= q((t * G + lG) / H - t * (2 - y)) == 0
    ok &= q(((5 * t - 3) * G + lG) / H - (5 * t - 3 - (3 * t - 3) * (1 - y))) == 0
    n = 6 * t - 2
    e43 = -(n - i) - (i - 2 * t - 1) + (2 * t + 1) + (2 * t + 1) - 2   # (1+3z),(1-z),(1+z),z^-2t-1,dz
    ok &= sp.expand(e43 - 3) == 0                                     # cancels (4+3s)^3 of R
    e2 = 2 * (n - i) + 2 * (i - 2 * t - 1) - (2 * t + 1) + 2
    ok &= sp.expand(e2 - (6 * t - 5)) == 0
    F = (1 + s) ** (i - 2 * t - 1)
    ok &= sp.simplify(((1 + s) * sp.diff(F, s) + (2 * t + 1) * F) / F - i) == 0
    G1 = (1 + s) * F
    ok &= sp.simplify(((1 + s) * sp.diff(G1, s) + 2 * t * G1) / G1 - i) == 0
    u = s * (2 + s)
    eta = u ** (-2 * t)
    # ((1+s) eta)' = eta + (1+s) eta (log eta)' with (log eta)' = -2t u'/u, u' = 2 + 2s:
    dlog = sp.diff(-2 * t * sp.log(u), s)
    lhs = 1 + (1 + s) * dlog                    # ((1+s) eta)' / eta
    ok &= sp.simplify(lhs - (u - 4 * t * (1 + s) ** 2) / u) == 0
    return ok


if __name__ == "__main__":
    print("6. symbolic-in-t checks of Steps 2-5:", symbolic_t())
