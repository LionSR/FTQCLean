"""The "Moreover" part (a) by averaging over 2-dimensional subcodes (rains_thm15_proof.md §10).

Claim: the K = 2 shadow LP at n = 6t-1, d = 2t+1, together with the extra row
B_d <= 10 A_d  (equivalently 10 A_d - B_d >= 0, in the library normalisation of §1), is infeasible.
Then no ((6t-1, 3, 2t+1)) code exists: for a 3-dimensional code C, a Haar-random 2-dimensional
subcode has E[P' (x) P'] = (5/12) P (x) P + (1/12) (P (x) P) SWAP, so (unnormalised)
A_u(C) = (5 E[A'_u] - E[B'_u]) / 2 >= 0 forces E[10 A'_d - B'_d] >= 0 (normalised), i.e. some
2-dimensional subcode satisfies 10 A'_d >= B'_d.
Exact phase-1 simplex; prints the exact dual of the extra row and the support.
Usage: python3 rains_moreover_avg.py tmax
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rains_exact_lp import build, phase1, kraw


def solve(t):
    n, d = 6 * t - 1, 2 * t + 1
    rows, rhs, nv = build(n, d)            # K = 2 (r = n - 1), all rows; A_1..A_n, u_j, v_j
    P = 2 ** (n - 1)
    # extra row: 10 A_d - B_d >= 0, with 2^r B_d = sum_i A_i K_d(i):  10 P A_d - sum_i A_i K_d(i) >= 0
    nv2 = nv + 1
    rows = [r + [0] for r in rows]
    r = [0] * nv2
    for i in range(1, n + 1):
        r[i - 1] = 10 * P * (1 if i == d else 0) - kraw(n, d, i)
    r[nv] = -1
    rows.append(r)
    rhs.append(kraw(n, d, 0))              # move A_0 = 1 term: -(10P[0=d] - K_d(0)) = K_d(0)
    val, it, y = phase1(rows, rhs, nv2)
    return val, y


if __name__ == "__main__":
    for t in range(1, int(sys.argv[1]) + 1):
        val, y = solve(t)
        print(t, "INFEASIBLE" if val > 0 else "feasible", " dual of extra row:", y[-1], flush=True)
