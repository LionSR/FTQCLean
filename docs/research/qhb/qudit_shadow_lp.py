"""Exact feasibility of the qudit shadow LP for a ((n, K, d))_q code (qhb_qudit.md, Section 5).

Unknowns A_1..A_n >= 0 (A_0 = 1), Rains' normalisation, with K-scaled MacWilliams
  q^n B_j = K sum_i A_i K_j(i)     (Krawtchouk of the alphabet of q^2 letters),
  B_j = A_j (j < d),  B_j >= A_j (j >= d),
  shadow: sum_i (-1)^i (q-1)^(n-i) K_j(i) A_i >= 0 for all j  (QCode.quditShadow_lp).
Phase-1 simplex in exact rationals (rains_exact_lp.phase1).
Usage: python3 qudit_shadow_lp.py q K t [nmax [nmin]]  -> first n >= 4t+1 where the LP is feasible.
"""
import sys, os
from math import comb
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rains_exact_lp import phase1


def kraw(c, n, j, i):
    return sum((-1) ** m * c ** (j - m) * comb(i, m) * comb(n - i, j - m) for m in range(j + 1))


def feasible(q, K, n, d, shadow=True):
    c = q * q - 1
    Q = q ** n
    rows, rhs = [], []
    us = list(range(d, n + 1))
    nS = n + 1 if shadow else 0
    nv = n + len(us) + nS
    for j in range(n + 1):           # K sum_i A_i K_j(i) - q^n A_j  (= 0 for j < d, >= 0 else)
        r = [0] * nv
        for i in range(1, n + 1):
            r[i - 1] = K * kraw(c, n, j, i) - (Q if i == j else 0)
        if j >= d:
            r[n + us.index(j)] = -1
        rows.append(r)
        rhs.append(-(K * kraw(c, n, j, 0) - (Q if j == 0 else 0)))
    if shadow:
        for j in range(n + 1):
            r = [0] * nv
            for i in range(1, n + 1):
                r[i - 1] = (-1) ** i * (q - 1) ** (n - i) * kraw(c, n, j, i)
            r[n + len(us) + j] = -1
            rows.append(r)
            rhs.append(-((q - 1) ** n * kraw(c, n, j, 0)))
    val, it, y = phase1(rows, rhs, nv)
    return val == 0


if __name__ == "__main__":
    q, K, t = map(int, sys.argv[1:4])
    nmax = int(sys.argv[4]) if len(sys.argv) > 4 else 6 * t
    nmin = int(sys.argv[5]) if len(sys.argv) > 5 else 4 * t + 1
    d = 2 * t + 1
    for n in range(nmin, nmax + 1):
        f = feasible(q, K, n, d)
        print("q=%d K=%d t=%d n=%d: %s" % (q, K, t, n, "feasible" if f else "INFEASIBLE"), flush=True)
        if f:
            break
