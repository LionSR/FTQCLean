"""Exact (rational) feasibility of the shadow linear program for a ((n, 2, d)) qubit code.

Unknowns A_1..A_n >= 0 (A_0 = 1), in the library's normalisation (r = n - 1, K = 2):
  2^r B_j = sum_i A_i K_j(i),   2^r S_j = sum_i A_i (-1)^i K_j(i),
  B_j = A_j for j < d,  B_j >= A_j for j >= d,  S_j >= 0.
Phase-1 simplex in exact rationals (python-flint fmpq), Bland's rule.
Prints INFEASIBLE (no such code) or FEASIBLE.  Usage: python3 rains_exact_lp.py d n
"""
from flint import fmpq
from math import comb
import sys


def kraw(n, j, i):
    return sum((-1) ** m * 3 ** (j - m) * comb(i, m) * comb(n - i, j - m) for m in range(j + 1))


def build(n, d):
    r = n - 1
    P = 2 ** r
    rows, rhs = [], []
    # variables: A_1..A_n | u_j (j >= d) | v_j (j = 0..n)
    nA = n
    us = list(range(d, n + 1))
    nv = nA + len(us) + (n + 1)
    for j in range(n + 1):
        row = [0] * nv
        for i in range(1, n + 1):
            row[i - 1] = kraw(n, j, i) - (P if i == j else 0)
        if j >= d:
            row[nA + us.index(j)] = -P
        rows.append(row)
        rhs.append(-(kraw(n, j, 0) - (P if j == 0 else 0)))
    for j in range(n + 1):
        row = [0] * nv
        for i in range(1, n + 1):
            row[i - 1] = (-1) ** i * kraw(n, j, i)
        row[nA + len(us) + j] = -P
        rows.append(row)
        rhs.append(-kraw(n, j, 0))
    return rows, rhs, nv


def phase1(rows, rhs, nv):
    m = len(rows)
    T = []
    for k in range(m):
        sgn = -1 if rhs[k] < 0 else 1
        T.append([fmpq(sgn * x) for x in rows[k]] + [fmpq(1 if a == k else 0) for a in range(m)]
                 + [fmpq(sgn * rhs[k])])
    ncol = nv + m
    basis = [nv + k for k in range(m)]
    # objective: minimise sum of artificials -> reduced costs
    obj = [fmpq(0)] * (ncol + 1)
    for k in range(m):
        for c in range(ncol + 1):
            obj[c] -= T[k][c]
    for c in range(nv, ncol):
        obj[c] += 1
    it = 0
    while True:
        it += 1
        ent = next((c for c in range(ncol) if obj[c] < 0), None)
        if ent is None:
            break
        best, lv = None, None
        for k in range(m):
            a = T[k][ent]
            if a > 0:
                ratio = T[k][-1] / a
                if best is None or ratio < best or (ratio == best and basis[k] < basis[lv]):
                    best, lv = ratio, k
        piv = T[lv][ent]
        T[lv] = [x / piv for x in T[lv]]
        for k in range(m):
            if k != lv and T[k][ent] != 0:
                f = T[k][ent]
                T[k] = [x - f * y for x, y in zip(T[k], T[lv])]
        f = obj[ent]
        obj = [x - f * y for x, y in zip(obj, T[lv])]
        basis[lv] = ent
    signs = [(-1 if rhs[k] < 0 else 1) for k in range(m)]
    y = [signs[k] * (1 - obj[nv + k]) for k in range(m)]
    return -obj[-1], it, y


def certificate(n, y):
    """Integer library-format certificate (wB, wS) from the Farkas vector y (see docstring)."""
    from math import lcm
    den = 1
    for v in y:
        den = lcm(den, int(v.q))
    yi = [int(v * den) for v in y]
    wB = [-yi[j] for j in range(n + 1)]
    wS = [yi[n + 1 + j] for j in range(n + 1)]
    g = 0
    for v in wB + wS:
        from math import gcd
        g = gcd(g, abs(v))
    return [v // g for v in wB], [v // g for v in wS]


def check_certificate(n, d, wB, wS):
    """Library conditions of QCode.not_distGE_of_shadowLP_le with r = n - 1 (K = 2)."""
    P = 2 ** (n - 1)
    w = [sum(wB[j] * (kraw(n, j, i) - (P if i == j else 0)) - wS[j] * (-1) ** i * kraw(n, j, i)
             for j in range(n + 1)) for i in range(n + 1)]
    return (all(wB[j] <= 0 for j in range(d, n + 1)) and all(v >= 0 for v in wS)
            and w[0] > 0 and all(v >= 0 for v in w[1:]))


if __name__ == "__main__":
    d, n = int(sys.argv[1]), int(sys.argv[2])
    rows, rhs, nv = build(n, d)
    val, it, y = phase1(rows, rhs, nv)
    if val > 0 and len(sys.argv) > 3:
        yB = [(j, y[j]) for j in range(n + 1) if y[j] != 0]
        yS = [(j, y[n + 1 + j]) for j in range(n + 1) if y[n + 1 + j] != 0]
        sc = max(abs(v) for _, v in yB + yS)
        print("  B-rows j:", [j for j, _ in yB])
        print("  S-rows j:", [j for j, _ in yS])
        print("  wB/max:", ["%.3g" % float(v / sc) for _, v in yB])
        print("  wS/max:", ["%.3g" % float(v / sc) for _, v in yS])
    if val > 0 and len(sys.argv) > 4:
        import json
        wB, wS = certificate(n, y)
        print("  integer certificate passes the library conditions:", check_certificate(n, d, wB, wS),
              " max digits:", max(len(str(abs(v))) for v in wB + wS))
        json.dump({"d": d, "n": n, "wB": wB, "wS": wS}, open(sys.argv[4], "w"))
    print("d=%d n=%d: %s (phase-1 optimum %s, %d pivots)"
          % (d, n, "INFEASIBLE" if val > 0 else "FEASIBLE", float(val), it), flush=True)


def phase1_x(rows, rhs, nv):
    """Phase 1 as above, returning (optimum, x) with x the basic solution (length nv)."""
    m = len(rows)
    T = []
    for k in range(m):
        sgn = -1 if rhs[k] < 0 else 1
        T.append([fmpq(sgn * x) for x in rows[k]] + [fmpq(1 if a == k else 0) for a in range(m)]
                 + [fmpq(sgn * rhs[k])])
    ncol = nv + m
    basis = [nv + k for k in range(m)]
    obj = [fmpq(0)] * (ncol + 1)
    for k in range(m):
        for c in range(ncol + 1):
            obj[c] -= T[k][c]
    for c in range(nv, ncol):
        obj[c] += 1
    while True:
        ent = next((c for c in range(ncol) if obj[c] < 0), None)
        if ent is None:
            break
        best, lv = None, None
        for k in range(m):
            a = T[k][ent]
            if a > 0:
                ratio = T[k][-1] / a
                if best is None or ratio < best or (ratio == best and basis[k] < basis[lv]):
                    best, lv = ratio, k
        piv = T[lv][ent]
        T[lv] = [x / piv for x in T[lv]]
        for k in range(m):
            if k != lv and T[k][ent] != 0:
                f = T[k][ent]
                T[k] = [x - f * y for x, y in zip(T[k], T[lv])]
        f = obj[ent]
        obj = [x - f * y for x, y in zip(obj, T[lv])]
        basis[lv] = ent
    x = [fmpq(0)] * nv
    for k, b in enumerate(basis):
        if b < nv:
            x[b] = T[k][-1]
    return -obj[-1], x
