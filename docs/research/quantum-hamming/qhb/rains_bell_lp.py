"""Bell-form (K = 1) shadow LP for impure codes (qhb_crude_route.md, Section 12).

An impure ((n, 2, 2t+1)) code gives, via psi = (|0_L 0> + |1_L 1>)/sqrt 2, an enumerator
A'(x, y) = x A + y (B - A) of length N = n + 1 that is invariant under M, so
A' = sum_k c_k (x+y)^(N-2k) (y(x-y))^k, k = 0..floor(N/2).  Constraints used:
  A'_0 = 1,  A'_j >= 0 for 1 <= j <= J,  and the shadow S' >= 0, which (Section 12) is
  [z^i] C((1-z)/8) >= 0 for all i, where C(w) = sum_k c_k w^k.
If this LP is infeasible, no impure ((n, 2, 2t+1)) code exists.  Exact phase-1 simplex.
Usage: python3 rains_bell_lp.py t N J
"""
from flint import fmpq
from math import comb
import sys
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from rains_exact_lp import phase1


def aprime_rows(N, J):
    """[y^j] (1+y)^(N-2k) (y - y^2)^k as rows j = 0..J, columns k."""
    K = N // 2 + 1
    rows = []
    for j in range(J + 1):
        row = []
        for k in range(K):
            v = 0
            for l in range(k + 1):          # (y - y^2)^k = y^k sum_l C(k,l) (-y)^l
                e = j - k - l
                if 0 <= e <= N - 2 * k:
                    v += comb(N - 2 * k, e) * comb(k, l) * (-1) ** l
            row.append(v)
        rows.append(row)
    return rows


def shadow_rows(N):
    """[z^i] ((1-z)/8)^k, scaled by 8^(K-1) to integers: rows i, columns k."""
    K = N // 2 + 1
    return [[comb(k, i) * (-1) ** i * 8 ** (K - 1 - k) for k in range(K)] for i in range(K)]


def solve(t, N, J):
    K = N // 2 + 1
    Ar = aprime_rows(N, J)
    Sr = shadow_rows(N)
    # variables: c_k = p_k - m_k (free), slacks for A'_j >= 0 (j = 1..J) and shadow rows
    nv = 2 * K + J + K
    rows, rhs = [], []
    r0 = [0] * nv
    for k in range(K):
        r0[k], r0[K + k] = Ar[0][k], -Ar[0][k]
    rows.append(r0); rhs.append(1)
    for j in range(1, J + 1):
        r = [0] * nv
        for k in range(K):
            r[k], r[K + k] = Ar[j][k], -Ar[j][k]
        r[2 * K + j - 1] = -1
        rows.append(r); rhs.append(0)
    for i in range(K):
        r = [0] * nv
        for k in range(K):
            r[k], r[K + k] = Sr[i][k], -Sr[i][k]
        r[2 * K + J + i] = -1
        rows.append(r); rhs.append(0)
    val, it, y = phase1(rows, rhs, nv)
    return val, y


if __name__ == "__main__":
    t, N, J = map(int, sys.argv[1:4])
    val, y = solve(t, N, J)
    print("t=%d N=%d J=%d: %s" % (t, N, J, "INFEASIBLE" if val > 0 else "feasible"), flush=True)
