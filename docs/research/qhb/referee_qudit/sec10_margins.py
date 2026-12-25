"""Independent recomputation of the margins of qhb_qudit_uniform.md §10 (c0 = 24).
Written from the note's formulas, not from Cert.lean: rho = (1 - (c+1) t/(cn - (c+5/2)s + 5/2))^2,
kappa = cA, A = (2n-2t-s-1)/(2t-s), mu = (2n-2t-s-1)/(2t-s+1),
theta = max(1/sqrt(c mu g_s), 4/(s(c-1))) (4/(c-1) for s = 1), margin = rho - rhs,
rhs = (c+1)(1-rho)(1+theta)/(cA-1) + (2-rho) theta.  theta with the exact square root (mpmath,
60 digits) and, separately, with an upward rounding like the note's (6 decimals)."""
from fractions import Fraction as Fr
from mpmath import mp, mpf, sqrt, floor
mp.dps = 60
c = 24
def theta(s, mu, rounded):
    if s == 1: return mpf(4) / (c - 1)
    g = mpf(s - 1) / (2 * s); r = sqrt(c * mpf(mu.numerator) / mu.denominator * g)
    if rounded: r = floor(r * 10**6) / 10**6          # lower bound for the root, theta rounded up
    return max(1 / r, mpf(4) / (s * (c - 1)))
def marg(rho, A, th):
    rho = mpf(rho.numerator) / rho.denominator; A = mpf(A.numerator) / A.denominator
    return rho - ((c + 1) * (1 - rho) * (1 + th) / (c * A - 1) + (2 - rho) * th)
for rounded in (False, True):
    # region I
    w1 = (9, None)
    for t in range(1, 41):
        n = 4 * t + 1
        for s in range(1, 2 * t):
            rho = (1 - Fr(c + 1) * t / (c * n - Fr(2 * c + 5, 2) * s + Fr(5, 2))) ** 2
            A = Fr(2 * n - 2 * t - s - 1, 2 * t - s); mu = Fr(2 * n - 2 * t - s - 1, 2 * t - s + 1)
            th = theta(s, mu, rounded)
            assert th * s * (c - 1) >= 4 - mpf(10)**-40
            if s >= 2: assert th**2 * c * mu * Fr(s - 1, 2 * s) >= 1 - mpf(10)**-40
            m = marg(rho, A, th)
            if m < w1[0]: w1 = (m, (t, s))
    # region II
    w2 = (9, None); T = 40
    for i in range(400):
        x0 = Fr(2 * i, 400); x1 = Fr(2 * (i + 1), 400)
        rho = (1 - Fr(c + 1) / (4 * c - (c + Fr(5, 2)) * x1)) ** 2
        A = (6 - x0) / (2 - x0); mu = 1 + 4 / (2 - x0 + Fr(1, T))
        lo = max(1, int(x0 * T) + 1); hi = max(lo, 41)
        th = max(theta(s, mu, rounded) for s in range(lo, hi + 1))
        m = marg(rho, A, th)
        if m < w2[0]: w2 = (m, i)
    print("rounded" if rounded else "exact sqrt", ": region I min", mp.nstr(w1[0], 7), w1[1],
          " region II min", mp.nstr(w2[0], 7), "interval", w2[1])
# coverage of region II: every t > 40, 1 <= s <= 2t-1 lies in an interval i = floor(200 s/t) with lo<=s
bad = 0
for t in range(41, 3000):
    for s in range(1, 2 * t):
        i = (200 * s) // t; x0 = Fr(2 * i, 400)
        lo = max(1, int(x0 * 40) + 1)
        if not (i < 400 and s >= lo and x0 * t <= s): bad += 1
print("coverage t = 41..2999: failures", bad)
