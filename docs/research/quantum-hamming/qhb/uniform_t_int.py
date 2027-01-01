"""Exact check, in integers, that L_t(s)^2 - V_t(n) B_t(n, s) has nonnegative coefficients as a
polynomial in x = n - (6t - 1), for 1 <= s <= 2t.  Everything is scaled by t! (so by (t!)^2 for
the difference), which does not change signs.  Usage: python3 uniform_t_int.py tmin tmax
"""
from math import comb, factorial
import sys


def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r


def padd(a, b, c=1):
    r = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        r[i] += x
    for i, y in enumerate(b):
        r[i] += c * y
    return r


def scaled_binoms(c, t):
    """[t!/j! * j! C(x + c, j)] = t! C(x + c, j) as integer polynomials in x, j = 0..t."""
    out = []
    falling = [1]
    for j in range(t + 1):
        out.append([factorial(t) // factorial(j) * v for v in falling])
        falling = pmul(falling, [c - j, 1])
    return out


def check(t):
    n0 = 6 * t - 1
    bn = scaled_binoms(n0, t)
    V = [0]
    for i in range(t + 1):
        V = padd(V, [3 ** i * v for v in bn[i]])
    bad = []
    for s in range(1, 2 * t + 1):
        bs = scaled_binoms(n0 - s, t)
        L = [0]
        for k in range(t + 1):
            for m in range(k + 1):
                L = padd(L, [(-1) ** m * 3 ** (k - m) * comb(s, m) * v for v in bs[k - m]])
        B = [0]
        for j in range(t + 1):
            w = sum(comb(s, r) for r in range(s + 1) if s + r + 2 * j <= 2 * t)
            if w:
                B = padd(B, [w * 2 ** s * 3 ** j * v for v in bs[j]])
        D = padd(pmul(L, L), pmul(V, B), -1)
        if any(c < 0 for c in D):
            bad.append(s)
    return bad


if __name__ == "__main__":
    for t in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        bad = check(t)
        print(t, "all coefficients >= 0" if not bad else "NEGATIVE at s = %s" % bad, flush=True)
