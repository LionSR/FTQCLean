"""Closed-form dual certificate for Rains' bound at d = 2t + 1, n = 6t - 2, every code (K = 2).

Define, for integer i (beta = 2 for integrality, any beta > 0 works):
  Dm(i) = (2i - 5t)   * prod_{k=t+1}^{3t-1} (i - 2k)        [= 2 (g_B - h)/beta]
  Dp(i) = (2i - 15t + 8) * prod_{k=t}^{3t-2} (i - 2k - 1)   [= 2 (g_B + h)/beta]
  g_B = (Dp + Dm)/2,  h = (Dp - Dm)/2   (up to the positive factor beta/2).
Krawtchouk coefficients: wB_j = 4^-n sum_i g_B(i) K_i(j),  wS_j = 4^-n sum_i h(i) K_i(j).
Library certificate (QCode.not_distGE_of_shadowLP_le, r = n - 1):
  w_i = sum_j wB_j (K_j(i) - 2^r [i=j]) - sum_j wS_j (-1)^i K_j(i)
      = g_B(i) - (-1)^i h(i) - 2^r wB_i.
Checks (exact integers/rationals): wB_j = 0 for j > 2t; wS_j >= 0 for all j;
w_i >= 0 for all i >= 1 and w_0 > 0.  Usage: python3 rains_closed_form.py tmax
"""
from fractions import Fraction as Fr
from math import comb, prod
import sys


def kraw_table(n):
    """K[j][i] = K_j(i) for the quaternary Krawtchouk polynomials of length n."""
    K = [[0] * (n + 1) for _ in range(n + 1)]
    for i in range(n + 1):
        # generating function (1+3z)^(n-i) (1-z)^i
        a = [comb(n - i, k) * 3 ** k for k in range(n - i + 1)]
        b = [comb(i, k) * (-1) ** k for k in range(i + 1)]
        for p, x in enumerate(a):
            for q, y in enumerate(b):
                K[p + q][i] += x * y
    return K


def check(t, K=None):
    n = 6 * t - 2
    r = n - 1
    if K is None:
        K = kraw_table(n)
    Dm = [(2 * i - 5 * t) * prod(i - 2 * k for k in range(t + 1, 3 * t)) for i in range(n + 1)]
    Dp = [(2 * i - 15 * t + 8) * prod(i - 2 * k - 1 for k in range(t, 3 * t - 1))
          for i in range(n + 1)]
    gB = [Fr(Dp[i] + Dm[i], 2) for i in range(n + 1)]
    h = [Fr(Dp[i] - Dm[i], 2) for i in range(n + 1)]
    N4 = 4 ** n
    wB = [sum(gB[i] * K[i][j] for i in range(n + 1)) / N4 for j in range(n + 1)]
    wS = [sum(h[i] * K[i][j] for i in range(n + 1)) / N4 for j in range(n + 1)]
    w = [gB[i] - (-1) ** i * h[i] - 2 ** r * wB[i] for i in range(n + 1)]
    okB = all(wB[j] == 0 for j in range(2 * t + 1, n + 1))
    okS = all(v >= 0 for v in wS)
    okw = w[0] > 0 and all(v >= 0 for v in w[1:])
    zero_w = [i for i in range(n + 1) if w[i] == 0]
    minS = min((float(v / wB[0]), j) for j, v in enumerate(wS) if v != 0)
    minw = min((float(w[i] / w[0]), i) for i in range(1, 2 * t)) if t > 1 else None
    return okB, okS, okw, zero_w == list(range(2 * t, n + 1)), minS, minw


if __name__ == "__main__":
    for t in range(1, int(sys.argv[1]) + 1):
        okB, okS, okw, zpat, minS, minw = check(t)
        print(t, "wB_j=0 (j>2t):", okB, " wS>=0:", okS, " w>=0, w0>0:", okw,
              " w_i=0 exactly for i>=2t:", zpat, " min wS/wB0 (nonzero): %.3g at j=%d" % minS,
              " min w_i/w_0 (i<2t):", None if minw is None else "%.3g at i=%d" % minw, flush=True)


def recurrences(t, K=None):
    """Check the two-step hypergeometric recurrences of wS and w (Section 12 (6))."""
    n = 6 * t - 2
    r = n - 1
    if K is None:
        K = kraw_table(n)
    Dm = [(2 * i - 5 * t) * prod(i - 2 * k for k in range(t + 1, 3 * t)) for i in range(n + 1)]
    Dp = [(2 * i - 15 * t + 8) * prod(i - 2 * k - 1 for k in range(t, 3 * t - 1))
          for i in range(n + 1)]
    gB = [Fr(Dp[i] + Dm[i], 2) for i in range(n + 1)]
    h = [Fr(Dp[i] - Dm[i], 2) for i in range(n + 1)]
    N4 = 4 ** n
    wB = [sum(gB[i] * K[i][j] for i in range(n + 1)) / N4 for j in range(n + 1)]
    wS = [sum(h[i] * K[i][j] for i in range(n + 1)) / N4 for j in range(n + 1)]
    w = [gB[i] - (-1) ** i * h[i] - 2 ** r * wB[i] for i in range(n + 1)]
    ok = wS[1] == 0 and wS[0] == wB[0] / 2
    ok &= t < 2 or (wS[2] == wB[0] * Fr(t - 1, 2 * (3 * t - 1))
                    and wS[3] == wB[0] * Fr(3 * (t - 1), 2 * (3 * t - 1) * (3 * t - 2))
                    and w[1] == w[0] * Fr(n - 2, n))
    for j in range(2, 2 * t - 2, 2):
        ok &= wS[j + 2] == wS[j] * Fr(2 * t - 2 - j, n - j)
    for j in range(3, 2 * t - 2, 2):
        ok &= wS[j + 2] == wS[j] * Fr((2 * t - 1 - j) * (j + 1), (j - 1) * (n - 1 - j))
    for i in range(0, 2 * t - 2, 2):
        ok &= w[i + 2] == w[i] * Fr(2 * t - 2 - i, n - i)
    for i in range(1, 2 * t - 2, 2):
        ok &= w[i + 2] == w[i] * Fr((2 * t - 1 - i) * (n - 3 - i), (n - 1 - i) ** 2)
    return ok


def ff(a, k):
    """Falling factorial a (a-1) ... (a-k+1)."""
    p = 1
    for i in range(k):
        p *= a - i
    return p


def wS_closed(t, j, wB0):
    """Conjectured closed form of wS_j (Section 12 (7))."""
    k, odd = divmod(j, 2)
    if not odd:
        return wB0 / 2 * Fr(comb(t - 1, k), comb(3 * t - 1, k))
    return wB0 / 2 * Fr(3 * k * ff(t - 1, k), (3 * t - 1) * ff(3 * t - 2, k))


def check_wS_closed(t):
    n = 6 * t - 2
    K = kraw_table(n)
    Dm = [(2 * i - 5 * t) * prod(i - 2 * k for k in range(t + 1, 3 * t)) for i in range(n + 1)]
    Dp = [(2 * i - 15 * t + 8) * prod(i - 2 * k - 1 for k in range(t, 3 * t - 1))
          for i in range(n + 1)]
    gB = [Fr(Dp[i] + Dm[i], 2) for i in range(n + 1)]
    h = [Fr(Dp[i] - Dm[i], 2) for i in range(n + 1)]
    N4 = 4 ** n
    wB0 = sum(gB[i] * K[i][0] for i in range(n + 1)) / N4
    wS = [sum(h[i] * K[i][j] for i in range(n + 1)) / N4 for j in range(n + 1)]
    return all(wS[j] == wS_closed(t, j, wB0) for j in range(n + 1))
