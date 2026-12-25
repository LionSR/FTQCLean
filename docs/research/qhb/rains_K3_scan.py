"""Ansatz scan for the K = 3 certificate at n = 6t - 1, d = 2t + 1 (rains_thm15_proof.md §10).

  g - h = (2i - a) prod_{k=t+1}^{3t-1} (i - 2k),   g + h = (2i - b) prod_{k=t+1}^{3t-1} (i - 2k - 1),
  K wB = 4^-n Krawtchouk transform of g,  wS = 4^-n transform of h,
  w_i = g(i) - (-1)^i h(i) - 2^n wB_i.
a = 4t(1 + 1/K) is forced by w_{2t} = 0.  Prints the b in a grid for which (L1)-(L4) hold.
"""
import sys, os
from fractions import Fraction as Fr
from math import prod
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rains_closed_form import kraw_table


def cert(t, K, a, b, Kt=None):
    n = 6 * t - 1
    Kt = Kt or kraw_table(n)
    pe = [prod(i - 2 * k for k in range(t + 1, 3 * t)) for i in range(n + 1)]
    po = [prod(i - 2 * k - 1 for k in range(t + 1, 3 * t)) for i in range(n + 1)]
    Dm = [(2 * i - a) * pe[i] for i in range(n + 1)]
    Dp = [(2 * i - b) * po[i] for i in range(n + 1)]
    g = [Fr(Dp[i] + Dm[i]) / 2 for i in range(n + 1)]
    h = [Fr(Dp[i] - Dm[i]) / 2 for i in range(n + 1)]
    N4 = 4 ** n
    wB = [sum(g[i] * Kt[i][j] for i in range(n + 1)) / (N4 * K) for j in range(n + 1)]
    wS = [sum(h[i] * Kt[i][j] for i in range(n + 1)) / N4 for j in range(n + 1)]
    w = [g[i] - (-1) ** i * h[i] - 2 ** n * wB[i] for i in range(n + 1)]
    return n, wB, wS, w


def valid(t, K, a, b, Kt=None):
    n, wB, wS, w = cert(t, K, a, b, Kt)
    d = 2 * t + 1
    for s in (1, -1):
        if (all(s * wB[j] <= 0 for j in range(d, n + 1)) and all(s * v >= 0 for v in wS)
                and s * w[0] > 0 and all(s * v >= 0 for v in w[1:])):
            return s
    return 0


if __name__ == "__main__":
    K = 3
    for t in range(1, int(sys.argv[1]) + 1):
        n = 6 * t - 1
        Kt = kraw_table(n)
        a = Fr(4 * t) * (1 + Fr(1, K))
        good = [Fr(x, 6) for x in range(0, 6 * 40 * t) if valid(t, K, a, Fr(x, 6), Kt)]
        print(t, "a =", a, " valid b/t range:", (float(min(good) / t), float(max(good) / t)) if good else None,
              " count", len(good), flush=True)


def endpoints(t, K=3):
    """Every weight is affine in b: find the exact valid interval of b and the tight weights."""
    n = 6 * t - 1
    Kt = kraw_table(n)
    a = Fr(4 * t) * (1 + Fr(1, K))
    _, B0, S0, W0 = cert(t, K, a, Fr(0), Kt)
    _, B1, S1, W1 = cert(t, K, a, Fr(1), Kt)
    lin = [("wS", j, S0[j], S1[j] - S0[j]) for j in range(n + 1)] + \
          [("w", i, W0[i], W1[i] - W0[i]) for i in range(n + 1)]
    # sign s = -1 orientation as found: require -value >= 0
    roots = sorted({-c0 / c1 for _, _, c0, c1 in lin if c1 != 0})
    good = [x for x in roots if valid(t, K, a, x, Kt)]
    lo, hi = min(good), max(good)
    tight = lambda x: [(nm, j) for nm, j, c0, c1 in lin if c0 + c1 * x == 0 and (c0 != 0 or c1 != 0)]
    return a, lo, hi, tight(lo), tight(hi)


if __name__ == "__main__" and len(sys.argv) > 2:
    for t in range(1, int(sys.argv[2]) + 1):
        a, lo, hi, tl, th = endpoints(t)
        print("t=%d a=%s  b in [%s, %s]  tight at lo: %s  at hi: %s" % (t, a, lo, hi, tl, th), flush=True)


def check_family(t):
    """The K = 3 family: a = 16t/3, b = (76t+30)/15; returns the orientation if (L1)-(L4) hold."""
    return valid(t, 3, Fr(16 * t, 3), Fr(76 * t + 30, 15))


if __name__ == "__main__" and len(sys.argv) > 3:
    for t in range(int(sys.argv[3]), int(sys.argv[4]) + 1):
        print(t, "family valid:", check_family(t) != 0, flush=True)
