"""Exact qutrit shadow LP: thresholds and dual certificates (qhb_qutrit_certificates.md).

Primal (Rains' normalisation, K = 2, d = 2t+1, c = q^2-1, kernel K_j = Krawtchouk of c):
  K sum_i A_i K_j(i) - q^n A_j  = 0 (j < d),  >= 0 (j >= d)      ["B rows"]
  sum_i (-1)^i (q-1)^(n-i) K_j(i) A_i >= 0 (all j)                  ["S rows"]
  A_0 = 1, A_i >= 0.
Infeasible iff a Farkas vector y exists: w_i := -sum_k y_k M_{k,i} >= 0 (i >= 1), w_0 > 0,
y free on equality rows and >= 0 on inequality rows.  `ansatz` adds the constraints
w_i = 0 for i > I as extra (equality) requirements on the dual by deleting the variables
A_i, i > I, from the primal: then a Farkas vector of the reduced primal is a dual with
w_i unrestricted for i > I -- so instead we keep A_i but make it FREE (sign-unrestricted),
which forces w_i = 0 at the optimum dual.

Exact phase-1 simplex, fraction-free (Bareiss) integer pivoting, numpy object arrays.
Usage: python3 qutrit_exact.py q t n [I]   (I = ansatz cutoff, default none)
"""
import sys
from math import comb
import numpy as np


def kraw(c, n, j, i):
    return sum((-1) ** m * c ** (j - m) * comb(i, m) * comb(n - i, j - m) for m in range(j + 1))


def rows_of(q, K, n, d, shadow=True):
    """Rows M (list of lists, columns A_1..A_n), constants m0, and kinds ('eq'/'ge')."""
    c = q * q - 1
    Q = q ** n
    kr = [[kraw(c, n, j, i) for i in range(n + 1)] for j in range(n + 1)]
    M, m0, kind, label = [], [], [], []
    for j in range(n + 1):
        M.append([K * kr[j][i] - (Q if i == j else 0) for i in range(1, n + 1)])
        m0.append(K * kr[j][0] - (Q if j == 0 else 0))
        kind.append('eq' if j < d else 'ge')
        label.append(('B', j))
    if shadow:
        for j in range(n + 1):
            M.append([(-1) ** i * (q - 1) ** (n - i) * kr[j][i] for i in range(1, n + 1)])
            m0.append((q - 1) ** n * kr[j][0])
            kind.append('ge')
            label.append(('S', j))
    return M, m0, kind, label


def phase1(A, b):
    """min sum of artificials for A x = b, x >= 0 (integer data).  Returns (feasible, y) with y
    the (rational, as (num, den)) Farkas multipliers of the rows when infeasible."""
    m, nv = len(A), len(A[0])
    sg = [(-1 if b[k] < 0 else 1) for k in range(m)]
    T = np.empty((m + 1, nv + m + 1), dtype=object)
    for k in range(m):
        T[k, :nv] = [sg[k] * x for x in A[k]]
        T[k, nv:nv + m] = [1 if a == k else 0 for a in range(m)]
        T[k, -1] = sg[k] * b[k]
    T[m, :] = -T[:m, :].sum(axis=0)
    T[m, nv:nv + m] = 0
    D = 1
    basis = list(range(nv, nv + m))
    degen = 0
    while True:
        obj = T[m, :-1]
        neg = [c for c in range(nv + m) if obj[c] < 0]
        if not neg:
            break
        ent = neg[0] if degen > 50 else min(neg, key=lambda c: obj[c])
        col = T[:m, ent]
        best, lv = None, None
        for k in range(m):
            a = col[k]
            if a > 0:
                if best is None:
                    best, lv = (T[k, -1], a), k
                else:
                    lhs, rhs = T[k, -1] * best[1], best[0] * a
                    if lhs < rhs or (lhs == rhs and basis[k] < basis[lv]):
                        best, lv = (T[k, -1], a), k
        degen = degen + 1 if T[lv, -1] == 0 else 0
        p = T[lv, ent]
        prow = T[lv, :].copy()
        f = T[:, ent].copy()
        T = (p * T - np.outer(f, prow))
        for k in range(m + 1):
            if k != lv:
                T[k, :] = T[k, :] // D
        T[lv, :] = prow
        D = p
        basis[lv] = ent
    val = T[m, -1]  # = -(optimum) * D
    if val == 0:
        return True, None
    # Farkas multipliers: y_k = sg_k * (1 - obj[nv+k]/D)  (rational)
    y = [(sg[k] * (D - T[m, nv + k]), D) for k in range(m)]
    return False, y


def build(q, K, n, d, shadow=True, I=None):
    """Primal in standard form.  Columns: A_1..A_n (>=0; free split for i > I), surplus for ge rows."""
    M, m0, kind, label = rows_of(q, K, n, d, shadow)
    ge = [k for k in range(len(M)) if kind[k] == 'ge']
    free = [] if I is None else list(range(I + 1, n + 1))
    nv = n + len(free) + len(ge)
    A, b = [], []
    for k in range(len(M)):
        r = list(M[k]) + [-M[k][i - 1] for i in free] + [0] * len(ge)
        if kind[k] == 'ge':
            r[n + len(free) + ge.index(k)] = -1
        A.append(r)
        b.append(-m0[k])
    return A, b, M, m0, label


def solve(q, t, n, I=None, shadow=True):
    from fractions import Fraction
    d = 2 * t + 1
    A, b, M, m0, label = build(q, 2, n, d, shadow, I)
    feas, y = phase1(A, b)
    if feas:
        return None
    yq = [Fraction(a, c) for a, c in y]
    w = [-sum(yq[k] * m0[k] for k in range(len(M)))]  # w_0 (> 0)
    w += [-sum(yq[k] * M[k][i - 1] for k in range(len(M))) for i in range(1, n + 1)]
    return yq, w, label


if __name__ == "__main__":
    import time
    q, t, n = map(int, sys.argv[1:4])
    I = int(sys.argv[4]) if len(sys.argv) > 4 else None
    t0 = time.time()
    r = solve(q, t, n, I)
    if r is None:
        print("q=%d t=%d n=%d I=%s: feasible (%.1fs)" % (q, t, n, I, time.time() - t0))
    else:
        yq, w, label = r
        print("q=%d t=%d n=%d I=%s: INFEASIBLE (%.1fs)" % (q, t, n, I, time.time() - t0))
        print("  w>0:", [i for i in range(n + 1) if w[i] > 0], " w<0:", [i for i in range(n + 1) if w[i] < 0])
        print("  B rows j>=d used:", [l[1] for l, v in zip(label, yq) if v != 0 and l[0] == 'B' and l[1] >= 2 * t + 1])
        print("  S rows used:", [l[1] for l, v in zip(label, yq) if v != 0 and l[0] == 'S'])
