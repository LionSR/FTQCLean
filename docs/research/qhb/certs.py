# Exact integer certificates for: no degenerate [[n, k, 5]] stabilizer code with k >= k0(n),
# k0(n) = (largest k allowed by Nemec–Tansuwannont eq. (18) at t = 2) + 1, for 11 <= n <= 59.
# Certificate (wB, wS) with wB_j >= 0 (j < 5), wB_j = 0 (j >= 5), wS_j >= 0, and
#   w_i := shadowLPWeight n r wB wS i,  r = n - k0:
#   w_i >= 0 for 1 <= i <= n,   and either w_0 > 0 (no degeneracy needed)
#   or w_0 + w_i > 0 for 1 <= i <= 4 (uses degeneracy: some A_i >= 1, 1 <= i <= 4).
import sys, math, json
from math import comb
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

def kraw(n, j, i):
    return sum((-1) ** s * 3 ** (j - s) * comb(i, s) * comb(n - i, j - s) for s in range(j + 1))

def nt_kmax(n):  # largest k with 2^(n-1-k) >= sum_{i<=2} 3^i C(n-4, i)
    V = sum(3 ** i * comb(n - 4, i) for i in range(3))
    k = n - 1
    while k >= 0 and 2 ** (n - 1 - k) < V: k -= 1
    return k

def weights(n, r, wB, wS):
    return [sum(wB[j] * (kraw(n, j, i) - (2 ** r if i == j else 0)) - wS[j] * ((-1) ** i * kraw(n, j, i))
                for j in range(n + 1)) for i in range(n + 1)]

def check(n, r, wB, wS, degen):
    w = weights(n, r, wB, wS)
    if any(x < 0 for x in wS) or any(wB[j] > 0 for j in range(5, n + 1)): return False
    if any(w[i] < 0 for i in range(1, n + 1)): return False
    return all(w[0] + w[i] > 0 for i in range(1, 5)) if degen else w[0] > 0

def find(n, r, degen):
    d = 5; N = n + 1
    # variables: wB_0..wB_4 (5), wS_0..wS_n (N)
    # variables: p_j, m_j (wB_j = p_j - m_j) for j < 5, q_j = -wB_j >= 0 for j >= 5, wS_j >= 0
    nv = 10 + (N - 5) + N
    def wrow(i):
        row = np.zeros(nv)
        for j in range(5):
            c = kraw(n, j, i) - (2 ** r if i == j else 0); row[j] = c; row[5 + j] = -c
        for j in range(5, N):
            row[10 + j - 5] = -(kraw(n, j, i) - (2 ** r if i == j else 0))
        for j in range(N): row[10 + N - 5 + j] = -((-1) ** i) * kraw(n, j, i)
        return row
    A_ub, b_ub = [], []
    rows = [wrow(i) for i in range(N)]
    for i in range(1, N):
        sc = max(1.0, np.abs(rows[i]).max()); A_ub.append(-rows[i] / sc); b_ub.append(0.0)
    if degen:
        for i in range(1, 5):
            rr = rows[0] + rows[i]; sc = max(1.0, np.abs(rr).max()); A_ub.append(-rr / sc); b_ub.append(-1e-6)
    else:
        sc = max(1.0, np.abs(rows[0]).max()); A_ub.append(-rows[0] / sc); b_ub.append(-1e-6)
    # normalisation: sum of variables (scaled) = 1
    res = linprog(np.zeros(nv), A_ub=np.array(A_ub), b_ub=np.array(b_ub),
                  A_eq=[np.ones(nv)], b_eq=[1.0], bounds=[(0, None)] * nv, method='highs')
    if res.status != 0: return None
    x = res.x
    for scale in [10 ** p for p in range(6, 40, 2)]:
        v = [int(round(xi * scale)) for xi in x]
        wB = [v[j] - v[5 + j] for j in range(5)] + [-v[10 + j - 5] for j in range(5, N)]
        wS = v[10 + N - 5:]
        if check(n, r, wB, wS, degen): return wB, wS
    return 'round-fail'

if __name__ == "__main__":
    out = {}
    for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        k0 = nt_kmax(n) + 1; r = n - k0
        c = find(n, r, False); degen = False
        if c is None or c == 'round-fail':
            c2 = find(n, r, True)
            c, degen = (c2, True) if c2 not in (None, 'round-fail') else (c if c else c2, True)
        ok = isinstance(c, tuple)
        print(n, 'k0', k0, 'r', r, 'certificate' if ok else c, '(uses degeneracy)' if ok and degen else '',
              ('max digits %d' % max(len(str(x)) for x in c[0] + c[1])) if ok else '', flush=True)
        if ok: out[n] = dict(k0=k0, r=r, degen=degen, wB=c[0], wS=[x for x in c[1]])
    json.dump(out, open(f'certs_{sys.argv[1]}_{sys.argv[2]}.json', 'w'))
