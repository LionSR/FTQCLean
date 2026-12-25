"""Independent recomputation of the margins of the d = 4 certificate (qhb_qudit_q34.md §4),
written from the formulas (not from Cert4.lean): c = 15, beta = 3,
rho = (1 - 16 t/(15 n - 18 s + 3))^2 at n = 4t+1, A = (6t+1-s)/(2t-s),
R(r) = 7 (s-r)/(r+1) + (15/7) mu r/(s-r+1), l(r) = 1/R(r) for r < s, theta = max_k l(k-1) + l(k+1),
margin = rho - [16 (1-rho)(1+theta)/(15A-1) + (2-rho) theta].
Region I: t <= 30, mu = (6t+1-s)/(2t-s+1).  Region II: 100 intervals x in [i/50,(i+1)/50], t > 30:
rho from x1, A from x0, mu = 1 + 4/(2 - x0 + 1/30); s <= 20 exact (s >= lo), s >= 21: 25 cells of
y = r/s with the cell bounds; theta = max(exact sums, 2 max_cell 1/Rcell)."""
from fractions import Fraction as F
def ell(mu, s, r):
    if r >= s or r < 0: return F(0)
    return 1 / (F(7) * (s - r) / (r + 1) + F(15, 7) * mu * r / (s - r + 1))
def theta(mu, s):
    return max((ell(mu, s, k - 1) if k > 0 else 0) + ell(mu, s, k + 1) for k in range(s + 2))
def marg(rho, A, th): return rho - (16 * (1 - rho) * (1 + th) / (15 * A - 1) + (2 - rho) * th)
w = (9, None)
for t in range(1, 31):
    n = 4 * t + 1
    for s in range(1, 2 * t):
        rho = (1 - F(16 * t, 15 * n - 18 * s + 3)) ** 2
        A = F(6 * t + 1 - s, 2 * t - s); mu = F(6 * t + 1 - s, 2 * t - s + 1)
        m = marg(rho, A, theta(mu, s))
        if m < w[0]: w = (m, (t, s))
print("region I : min margin", float(w[0]), "at (t, s) =", w[1])
w2 = (9, None)
for i in range(100):
    x0, x1 = F(i, 50), F(i + 1, 50)
    rho = (1 - 32 / (120 - 36 * x1)) ** 2; A = (6 - x0) / (2 - x0)
    mu = 1 + 4 / (2 - x0 + F(1, 30))
    lo = max(1, (3 * i) // 5 + 1)
    ths = [theta(mu, s) for s in range(lo, 21)]
    lam = F(0)
    for k in range(25):
        ya, yb = F(k, 25), F(k + 1, 25)
        den = 2 - x0 * (1 + ya) + F(1, 30)
        muC = (6 - x1 * (1 - ya)) / den if den > 0 else F(1000)
        mc = max(mu, muC)
        Rc = 7 * (1 - yb) / (yb + F(1, 21)) + F(15, 7) * mc * (ya / (1 - ya + F(1, 21)))
        assert Rc > 0
        lam = max(lam, 1 / Rc)
    th = max(ths + [2 * lam])
    m = marg(rho, A, th)
    if m < w2[0]: w2 = (m, i)
print("region II: min margin", float(w2[0]), "on interval i =", w2[1])
