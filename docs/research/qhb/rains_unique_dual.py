"""Uniqueness of the K = 2 feasible point at n = 6t-1, d = 2t+1 (rains_thm15_proof.md §10.2).

1. A*: the unique feasible point (exact), computed by solving the equalities with A_i = 0 off
   the support {0} U {even i >= 2t+2}.
2. A dual vector with zero objective: wB (j < d free, j >= d <= 0), wS >= 0, with
   w_0 = 0, w_i >= 0 for all i, and w_i >= 1 on Z = {i >= 1 : A*_i = 0}.  Exact phase-1 LP in
   the dual variables.  Then any feasible A has A_i = 0 on Z.
"""
import sys, os
from fractions import Fraction as Fr
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rains_exact_lp import kraw, phase1


def extremal(t):
    """Solve B_j = A_j (j <= 2t) with A supported on {0} U even [2t+2, n]; returns A* or None."""
    n, d = 6 * t - 1, 2 * t + 1
    P = 2 ** (n - 1)
    supp = [i for i in range(2 * t + 2, n + 1, 2)]
    # unknowns A_i, i in supp; equations sum_i A_i K_j(i) - P A_j = -(K_j(0) - P[j=0]), j < d
    import sympy as sp
    x = sp.symbols('x0:%d' % len(supp))
    eqs = []
    for j in range(d):
        e = kraw(n, j, 0) - (P if j == 0 else 0) + sum(x[k] * (kraw(n, j, i) - (P if i == j else 0))
                                                     for k, i in enumerate(supp))
        eqs.append(e)
    sol = sp.solve(eqs, x, dict=True)
    if len(sol) != 1:
        return None
    A = [Fr(0)] * (n + 1)
    A[0] = Fr(1)
    for k, i in enumerate(supp):
        v = sol[0].get(x[k])
        if v is None or v.free_symbols:
            return None
        A[i] = Fr(int(v.p), int(v.q))
    return A


def dual(t, A):
    n, d = 6 * t - 1, 2 * t + 1
    P = 2 ** (n - 1)
    Z = [i for i in range(1, n + 1) if A[i] == 0]
    # variables: wBp_j, wBm_j (j < d), wBneg_j (j >= d, wB_j = -wBneg_j), wS_j >= 0, slacks s_i >= 0
    J1 = list(range(d))
    J2 = list(range(d, n + 1))
    nv = 2 * len(J1) + len(J2) + (n + 1) + (n + 1)
    rows, rhs = [], []
    def wcoef(i):
        """coefficients of w_i in the variable vector."""
        r = [0] * nv
        for a, j in enumerate(J1):
            c = kraw(n, j, i) - (P if i == j else 0)
            r[a] = c
            r[len(J1) + a] = -c
        for a, j in enumerate(J2):
            r[2 * len(J1) + a] = -(kraw(n, j, i) - (P if i == j else 0))
        base = 2 * len(J1) + len(J2)
        for j in range(n + 1):
            r[base + j] = -((-1) ** i) * kraw(n, j, i)
        return r
    base_s = 2 * len(J1) + len(J2) + n + 1
    for i in range(n + 1):
        r = wcoef(i)
        if i == 0:
            rows.append(r); rhs.append(0)                 # w_0 = 0
        else:
            r[base_s + i] = -1                            # w_i - s_i = (1 if i in Z else 0)
            rows.append(r); rhs.append(1 if i in Z else 0)
    val, it, y = phase1(rows, rhs, nv)
    return val == 0


if __name__ == "__main__":
    for t in range(1, int(sys.argv[1]) + 1):
        A = extremal(t)
        print(t, "A* =", None if A is None else [str(v) for v in A if v], flush=True)
        if A is not None:
            print("   zero-objective dual with w > 0 on Z exists:", dual(t, A), flush=True)
