"""Check V_t(n) B_t(n,s) <= L_t(s)^2 for 1 <= s <= 2t, n >= 6t-1, exactly.

Polynomials in x = n - (6t - 1) with Fraction coefficients. Reports, for each t, the
negative coefficients of D_s(x) = L_t(s)^2 - V_t B_t(n,s), and the minimum of the
ratio V B / L^2 over n in [6t-1, 6t-1+200].
"""
from fractions import Fraction as Fr
from math import comb
import sys

def pmul(a, b):
    r = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r

def padd(a, b, c=1):
    r = [Fr(0)] * max(len(a), len(b))
    for i, x in enumerate(a): r[i] += x
    for i, y in enumerate(b): r[i] += c * y
    return r

def binom_poly(c, j):
    """C(x + c, j) as a polynomial in x."""
    r = [Fr(1)]
    for i in range(j):
        r = pmul(r, [Fr(c - i), Fr(1)])
    f = 1
    for i in range(2, j + 1): f *= i
    return [v / f for v in r]

def check(t, nmax=200):
    n0 = 6 * t - 1
    V = [Fr(0)]
    for i in range(t + 1):
        V = padd(V, [3 ** i * v for v in binom_poly(n0, i)])
    neg = {}
    worst = (Fr(0), None)
    for s in range(1, 2 * t + 1):
        L = [Fr(0)]
        for k in range(t + 1):
            for m in range(k + 1):
                L = padd(L, [(-1) ** m * 3 ** (k - m) * comb(s, m) * v
                             for v in binom_poly(n0 - s, k - m)])
        B = [Fr(0)]
        for j in range(t + 1):
            w = sum(comb(s, r) for r in range(s + 1) if s + r + 2 * j <= 2 * t)
            if w:
                B = padd(B, [w * 2 ** s * 3 ** j * v for v in binom_poly(n0 - s, j)])
        D = padd(pmul(L, L), pmul(V, B), -1)
        bad = [(k, float(c)) for k, c in enumerate(D) if c < 0]
        if bad: neg[s] = bad
        ev = lambda p, x: sum(c * x ** k for k, c in enumerate(p))
        for x in range(0, nmax + 1, 1 if t <= 12 else 5):
            l2 = ev(L, x) ** 2
            r = ev(V, x) * ev(B, x) / l2 if l2 else Fr(10 ** 9)
            if r > worst[0]: worst = (r, (n0 + x, s))
    return neg, worst

if __name__ == "__main__":
    lo, hi = (1, int(sys.argv[1])) if len(sys.argv) == 2 else (int(sys.argv[1]), int(sys.argv[2]))
    for t in range(lo, hi + 1):
        neg, worst = check(t)
        print(t, "worst ratio %.4f at (n,s)=%s" % (float(worst[0]), worst[1]),
              "neg coeffs:" if neg else "all coeffs >= 0",
              {s: v[:3] for s, v in list(neg.items())[:3]} if neg else "", flush=True)
