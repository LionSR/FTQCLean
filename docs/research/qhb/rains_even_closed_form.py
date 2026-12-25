"""Closed-form dual certificate for Rains' even-distance bound: no ((6t+3, K >= 2, 2t+2)).

n = 6t + 3, d = 2t + 2, r = n - 1.  Define
  Dm(i) = prod_{k=t+1}^{3t+1} (i - 2k),   Dp(i) = prod_{k=t+1}^{3t+1} (i - 2k - 1) = Dm(i - 1),
  g = (Dp + Dm)/2,  h = (Dp - Dm)/2,
  wB_j = 4^-n sum_i g(i) K_i(j),  wS_j = 4^-n sum_i h(i) K_i(j),
  w_i = g(i) - (-1)^i h(i) - 2^r wB_i.
Checks: library conditions (L1)-(L4) of QCode.not_distGE_of_shadowLP_le, the support pattern,
and the conjectured closed forms wB_{2k} = wB_{2k+1} = wB_0 C(t,k)/C(3t+1,k),
wS_{2k} = 2 wB_0 C(t,k)/C(3t+1,k), wS_odd = 0.   Usage: python3 rains_even_closed_form.py tmax
"""
import sys, os
from fractions import Fraction as Fr
from math import comb, prod
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rains_closed_form import kraw_table


def certificate(t):
    n = 6 * t + 3
    r = n - 1
    K = kraw_table(n)
    Dm = [prod(i - 2 * k for k in range(t + 1, 3 * t + 2)) for i in range(n + 1)]
    Dp = [prod(i - 2 * k - 1 for k in range(t + 1, 3 * t + 2)) for i in range(n + 1)]
    g = [Fr(Dp[i] + Dm[i], 2) for i in range(n + 1)]
    h = [Fr(Dp[i] - Dm[i], 2) for i in range(n + 1)]
    N4 = 4 ** n
    wB = [sum(g[i] * K[i][j] for i in range(n + 1)) / N4 for j in range(n + 1)]
    wS = [sum(h[i] * K[i][j] for i in range(n + 1)) / N4 for j in range(n + 1)]
    w = [g[i] - (-1) ** i * h[i] - 2 ** r * wB[i] for i in range(n + 1)]
    return n, wB, wS, w


def check(t):
    n, wB, wS, w = certificate(t)
    d = 2 * t + 2
    # orientation: the product form fixes the sign up to a global factor; make wB_0 > 0
    sgn = 1 if wB[0] > 0 else -1
    wB, wS, w = [sgn * v for v in wB], [sgn * v for v in wS], [sgn * v for v in w]
    L = (all(wB[j] <= 0 for j in range(d, n + 1)) and all(v >= 0 for v in wS)
         and w[0] > 0 and all(v >= 0 for v in w[1:]))
    supp = (all(wB[j] == 0 for j in range(d, n + 1)) and all(w[i] == 0 for i in range(d, n + 1))
            and all(w[i] > 0 for i in range(d)))
    cf = all(wB[2 * k] == wB[0] * Fr(comb(t, k), comb(3 * t + 1, k)) and
             wB[2 * k + 1] == wB[2 * k] and wS[2 * k] == 2 * wB[2 * k] and wS[2 * k + 1] == 0
             for k in range(t + 1))
    return L, supp, cf, sgn


if __name__ == "__main__":
    for t in range(1, int(sys.argv[1]) + 1):
        print(t, "(L1)-(L4):", *check(t), flush=True)


def check_values(t):
    """The proved closed forms: with sign -1 (g = -(Dp+Dm)/2, h = (Dm-Dp)/2),
    2^r wB_{2m} = 2^r wB_{2m+1} = 2^(2t) (3t+1-m)!/(t-m)!, 2^r wS_{2m} = 2^(2t+1) (3t+1-m)!/(t-m)!,
    w_{2m} = w_{2m+1} = 2^(2t) (3t+1-m)!/(t-m)!  (m <= t), all other entries 0."""
    from math import factorial as fa
    n, wB, wS, w = certificate(t)
    r = n - 1
    wB, wS, w = [-v for v in wB], [-v for v in wS], [-v for v in w]
    X = lambda m: 2 ** (2 * t) * fa(3 * t + 1 - m) // fa(t - m)
    ok = True
    for j in range(n + 1):
        m, odd = divmod(j, 2)
        e = X(m) if m <= t else 0
        ok &= 2 ** r * wB[j] == e and w[j] == e
        ok &= 2 ** r * wS[j] == (2 * e if not odd else 0)
    return ok


if __name__ == "__main__":
    print("closed forms of wB, wS, w exact for t = 0..30:", all(check_values(t) for t in range(0, 31)))
