"""Rains' "Moreover" (count part) for every t: closed forms of the K = 3 certificate
(docs/research/rains/rains_moreover_every_t.md).

  python3 rains_k3_closed_form.py exact T   # closed forms == Krawtchouk transforms, t <= T
  python3 rains_k3_closed_form.py symbolic  # generating functions and residue identities, symbolic t
"""
import sys, os
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))


def desc(x, k):
    r = 1
    for i in range(k):
        r *= x - i
    return r


def closed(t):
    """v = 2^n wB, u = 2^n wS (scan normalisation of rains_K3_scan.cert), w = LP weights."""
    n = 6 * t - 1; c = 2 ** (2 * t - 1); Q = 45 * (2 * t + 1)
    v = [Fr(0)] * (n + 1); u = [Fr(0)] * (n + 1); w = [Fr(0)] * (n + 1)
    for m in range(t + 1):
        De = desc(3 * t - 1 - m, 2 * t - 1)
        v[2 * m] = Fr(c * De * 4 * (32 * m * m - (114 * t - 7) * m + 8 * t * (14 * t + 1)), Q)
        u[2 * m] = Fr(c * De * 128 * (t - m) * (t - 1 - m), 15 * (2 * t + 1))
        w[2 * m] = Fr(c * De * 16 * (t - m) * (8 * m + 2 * t + 13), Q)
    for m in range(t):
        Do = desc(3 * t - 2 - m, 2 * t - 1); De = desc(3 * t - 1 - m, 2 * t - 1)
        v[2 * m + 1] = Fr(c * Do * 4 * (3 * t - 1 - m) * (50 * t - 23 - 32 * m), Q)
        u[2 * m + 1] = Fr(c * Do * 8 * (3 * t - 1 - m) * (30 * t - 9 - 16 * m), 15 * (2 * t + 1))
        w[2 * m + 1] = Fr(c * De * 16 * (16 * t * t + 20 * t - 2 * t * m - 17 * m - 8 * m * m), Q)
    w[2 * t + 1] = Fr(16 * t * c * desc(2 * t - 1, 2 * t - 1), 15)
    return v, u, w


def exact(T):
    from rains_K3_scan import cert
    for t in range(1, T + 1):
        n, wB, wS, wq = cert(t, 3, Fr(16 * t, 3), Fr(76 * t + 30, 15))
        v, u, w = closed(t)
        ok = [2 ** n * x for x in wB] == v and [2 ** n * x for x in wS] == u and wq == w
        ok = ok and all(x >= 0 for x in u) and all(x >= 0 for x in w) and w[0] > 0
        ok = ok and all(v[j] == 0 for j in range(2 * t + 1, n + 1))
        print(t, ok, flush=True)
        assert ok


def symbolic():
    import sympy as sp
    t, s, z, x, l = sp.symbols('t s z x l')
    S = [(1 - x) ** 2, 2 * t * x * (1 - x), 2 * t * x * (1 - x) + 2 * t * (2 * t + 1) * x ** 2]

    def gen(q):  # sum_l C(2t-1+l, l) q(l) x^l = gen(q) (1-x)^{-2t-2}
        q = sp.Poly(sp.expand(q), l)
        return sp.expand(sum(q.coeff_monomial(l ** k) * S[k] for k in range(3)))
    Pv = sp.expand(gen(30 * t ** 2 + 15 * t + 50 * t * l - 7 * l + 32 * l ** 2).subs(x, z ** 2)
                   + z * gen((2 * t + l) * (18 * t + 9 + 32 * l)).subs(x, z ** 2))
    Pu = sp.expand(gen(16 * l * (l - 1)).subs(x, z ** 2)
                   + z * gen((2 * t + l) * (30 * t - 9 - 16 * (t - 1 - l))).subs(x, z ** 2))
    assert sp.expand(Pv - t * (2 * t + 1) * (z + 1) ** 2 * (29 * z ** 2 - 12 * z + 15)) == 0
    assert sp.expand(Pu - 2 * t * (2 * t + 1) * z * (z + 1) * (16 * z ** 2 - 7 * z + 7)) == 0
    R = lambda P: sp.factor(sp.simplify(P.subs(z, -s / (4 + 3 * s)) * (4 + 3 * s) ** 4))
    Rv, Ru = R(Pv), R(Pu)
    assert sp.expand(Rv - 32 * t * (2 * t + 1) * (s + 2) ** 2 * (25 * s ** 2 + 51 * s + 30)) == 0
    assert sp.expand(Ru + 16 * t * (2 * t + 1) * s * (s + 2) * (25 * s ** 2 + 49 * s + 28)) == 0
    a = sp.Rational(16, 3) * t; b = (76 * t + 30) / sp.Integer(15)
    # Y = y(s) (2+s)^{-2t}; d/ds (f (2+s)^{-2t}) = (f' - 2t f/(2+s)) (2+s)^{-2t}
    D = lambda f: sp.diff(f, s) - 2 * t * f / (2 + s)
    Ym = 2 * ((2 * t + 1) * (1 + s) ** 2 - D(s * (1 + s) ** 2)) + (4 * t + 4 - a) * s * (1 + s)
    Yp = 2 * ((2 * t + 1) * (1 + s) - D(s * (1 + s))) + (4 * t + 4 - b) * s
    nm = lambda e: sp.expand(sp.cancel(e * (2 + s) ** 2))
    assert sp.expand(nm(120 * (2 * t + 1) * (Ym + Yp)) - Rv) == 0
    assert sp.expand(nm(60 * (2 * t + 1) * (Yp - Ym)) - Ru) == 0
    print("generating functions, R_v, R_u and both residue identities: OK (symbolic t)")


if __name__ == "__main__":
    if sys.argv[1] == "exact":
        exact(int(sys.argv[2]))
    else:
        symbolic()
