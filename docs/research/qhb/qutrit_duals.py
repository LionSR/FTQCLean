"""Exact duals of the (relaxed) qutrit shadow LP for ((n, 2, 2t+1))_3 (qhb_qudit.md, Section 6).

Rows: K sum_i A_i K_j(i) - q^n A_j = 0 (j < d) [and >= 0 for j >= d unless relaxed];
shadow rows sum_i (-1)^i (q-1)^(n-i) K_j(i) A_i >= 0.  Relaxed: A_i free for i >= d and the
rows j >= d dropped.  Dual (Farkas) vector from phase 1; prints the zero pattern of the
certificate weights w_i and the supports of wB, wS.   Usage: python3 qutrit_duals.py q t n [full]
"""
import sys, os
from math import comb
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rains_exact_lp import phase1


def kraw(c, n, j, i):
    return sum((-1) ** m * c ** (j - m) * comb(i, m) * comb(n - i, j - m) for m in range(j + 1))


def solve(q, K, n, d, relaxed=True, free_from=None):
    c = q * q - 1
    Q = q ** n
    ff = d if free_from is None else free_from
    free = list(range(ff, n + 1)) if relaxed else []
    Brows = range(d) if relaxed else range(n + 1)
    us = [] if relaxed else list(range(d, n + 1))
    nv = n + len(free) + len(us) + (n + 1)
    rows, rhs = [], []
    col = lambda i: i - 1
    for j in Brows:
        r = [0] * nv
        for i in range(1, n + 1):
            r[col(i)] = K * kraw(c, n, j, i) - (Q if i == j else 0)
        for a, i in enumerate(free):
            r[n + a] = -r[col(i)]
        if j in us:
            r[n + len(free) + us.index(j)] = -1
        rows.append(r)
        rhs.append(-(K * kraw(c, n, j, 0) - (Q if j == 0 else 0)))
    for j in range(n + 1):
        r = [0] * nv
        for i in range(1, n + 1):
            r[col(i)] = (-1) ** i * (q - 1) ** (n - i) * kraw(c, n, j, i)
        for a, i in enumerate(free):
            r[n + a] = -r[col(i)]
        r[n + len(free) + len(us) + j] = -1
        rows.append(r)
        rhs.append(-((q - 1) ** n * kraw(c, n, j, 0)))
    val, it, y = phase1(rows, rhs, nv)
    nB = len(list(Brows))
    yB, yS = y[:nB], y[nB:]
    # certificate weights w_i = -(y . column_i), for i = 0..n (column 0 = -rhs)
    w = []
    for i in range(n + 1):
        if i == 0:
            w.append(sum(y[k] * rhs[k] for k in range(len(rows))))
        else:
            w.append(-sum(y[k] * rows[k][col(i)] for k in range(len(rows))))
    return val, yB, yS, w


if __name__ == "__main__":
    q, t, n = map(int, sys.argv[1:4])
    relaxed = len(sys.argv) <= 4
    d = 2 * t + 1
    val, yB, yS, w = solve(q, 2, n, d, relaxed)
    print("q=%d t=%d n=%d relaxed=%s: %s" % (q, t, n, relaxed, "INFEASIBLE" if val > 0 else "feasible"))
    if val > 0:
        print("  w>0 at", [i for i in range(n + 1) if w[i] > 0], " w<0 at", [i for i in range(n + 1) if w[i] < 0])
        print("  wB supp", [j for j, v in enumerate(yB) if v != 0], " wS supp", [j for j, v in enumerate(yS) if v != 0])
