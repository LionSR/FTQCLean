# LP check of Nemec–Tansuwannont, arXiv:2306.00048, Corollary 1 at t = 2 (proved there only for
# n >= N(2) = 60): is there a degenerate [[n, k, 5]] stabilizer code with
#   k > n - 1 - log2( sum_{i<=2} 3^i C(n-4, i) )   (violating eq. (18)) ?
# LP relaxation on the stabilizer enumerator A_j (stabilizer S, |S| = 2^(n-k)), normalizer
# enumerator B_j = 2^-(n-k) sum_i A_i K_j(i), shadow S_j = 2^-(n-k) sum_i (-1)^i A_i K_j(i) >= 0,
# B_j >= A_j, B_j = A_j for 1 <= j <= 4, degeneracy: A_1 + ... + A_4 >= 1.
# Infeasible LP => no such code (an LP certificate exists). Feasible => no conclusion.
import sys, math
import numpy as np
from scipy.optimize import linprog
from math import comb

def kraw(n, j, i):
    return sum((-1) ** s * 3 ** (j - s) * comb(i, s) * comb(n - i, j - s) for s in range(j + 1))

def feasible(n, k, d=5, degenerate=True):
    N = n + 1; r = n - k; scale = 2.0 ** r
    # variables a_i = A_i / 2^r (so sum a_i = 1)
    K = np.array([[kraw(n, j, i) for i in range(N)] for j in range(N)], dtype=float)
    A_eq, b_eq, A_ub, b_ub = [], [], [], []
    e0 = np.zeros(N); e0[0] = 1; A_eq.append(e0); b_eq.append(1 / scale)        # A_0 = 1
    A_eq.append(np.ones(N)); b_eq.append(1.0)                                     # sum A = 2^r
    for j in range(N):
        Bj = K[j] / 1.0          # B_j = sum_i A_i K_j(i) / 2^r = sum_i a_i K_j(i)
        Sj = np.array([(-1) ** i for i in range(N)]) * K[j]
        # B_j >= A_j  (in a-units: B_j / 2^r >= a_j)
        row = -Bj / scale; row[j] += 1; A_ub.append(row); b_ub.append(0.0)
        A_ub.append(-Sj); b_ub.append(0.0)                                         # shadow >= 0
        if 1 <= j < d:
            row = Bj / scale; row = row.copy(); row[j] -= 1; A_eq.append(row); b_eq.append(0.0)
    if degenerate:
        row = np.zeros(N); row[1:d] = -1; A_ub.append(row); b_ub.append(-1 / scale)  # sum_{1..4} A >= 1
    res = linprog(np.zeros(N), A_ub=np.array(A_ub), b_ub=np.array(b_ub), A_eq=np.array(A_eq),
                  b_eq=np.array(b_eq), bounds=[(0, None)] * N, method='highs')
    return res.status == 0

for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    qhb = math.floor(n - math.log2(1 + 3 * n + 9 * comb(n, 2)))
    nt = math.floor(n - 1 - math.log2(1 + 3 * (n - 4) + 9 * comb(n - 4, 2)))
    rows = []
    for k in range(nt + 1, qhb + 1):
        rows.append((k, feasible(n, k), feasible(n, k, degenerate=False)))
    print(n, 'QHB k <=', qhb, ' NT k <=', nt, ' k in gap: (k, degenerate LP feasible, any LP feasible)', rows, flush=True)
