# Exact integer certificates (see certs.py for the conditions). Dual LP:
#   maximise  m  subject to  w_i >= 0 (1 <= i <= n),  and  w_0 >= m  (plain)
#   or  w_0 + w_i >= m  (1 <= i <= 4, degenerate),
# variables wB_j free (j < 5), wB_j <= 0 (j >= 5), wS_j >= 0, column-scaled into [-1, 1].
# Then scale, round to integers, and verify exactly in integer arithmetic.
import sys, json, math
from math import comb
import numpy as np
from scipy.optimize import linprog
from certs import kraw, nt_kmax, weights, check

def find(n, r, degen):
    N = n + 1
    cols = []   # coefficient of each variable in w_i, as exact ints
    kinds = []  # ('B', j) or ('S', j)
    for j in range(N):
        cols.append([kraw(n, j, i) - (2 ** r if i == j else 0) for i in range(N)]); kinds.append(('B', j))
    for j in range(N):
        cols.append([-((-1) ** i) * kraw(n, j, i) for i in range(N)]); kinds.append(('S', j))
    nv = len(cols)
    cs = [max(1, max(abs(c) for c in col)) for col in cols]   # column scales
    M = np.array([[cols[v][i] / cs[v] for v in range(nv)] for i in range(N)])
    bounds = []
    for (kind, j) in kinds:
        if kind == 'B': bounds.append((-1, 1) if j < 5 else (-1, 0))
        else: bounds.append((0, 1))
    # variables x (nv) and m; maximise m
    A_ub, b_ub = [], []
    for i in range(1, N):
        A_ub.append(np.append(-M[i], 1.0)); b_ub.append(0.0)      # w_i >= m (uniform margin)
    if degen:
        for i in range(1, 5): A_ub.append(np.append(-(M[0] + M[i]), 1.0)); b_ub.append(0.0)
    else:
        A_ub.append(np.append(-M[0], 1.0)); b_ub.append(0.0)
    c = np.zeros(nv + 1); c[-1] = -1
    res = linprog(c, A_ub=np.array(A_ub), b_ub=np.array(b_ub), bounds=bounds + [(None, 1)], method='highs')
    if res.status != 0 or -res.fun <= 1e-12: return None
    x = res.x[:nv]
    for p in range(4, 60, 2):
        scale = 10 ** p
        v = [int(round(x[t] * scale)) for t in range(nv)]
        # undo column scaling: real variable = x / cs; multiply everything by L = lcm-ish: use product scale
        L = math.lcm(*cs)
        wB = [v[j] * (L // cs[j]) for j in range(N)]
        wS = [v[N + j] * (L // cs[N + j]) for j in range(N)]
        if check(n, r, wB, wS, degen): return wB, wS
    return 'round-fail'

if __name__ == "__main__":
    out = {}
    for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
        k0 = nt_kmax(n) + 1; r = n - k0
        res = None
        for degen in (False, True):
            c = find(n, r, degen)
            if isinstance(c, tuple): res = (c, degen); break
        if res:
            (wB, wS), degen = res
            # trim trailing zeros
            print(n, 'k0', k0, 'r', r, 'certificate', '(uses degeneracy)' if degen else '(plain LP)',
                  'max digits', max(len(str(abs(x))) for x in wB + wS), flush=True)
            out[n] = dict(k0=k0, r=r, degen=degen, wB=wB, wS=wS)
        else:
            print(n, 'k0', k0, 'r', r, 'NO CERTIFICATE', c, flush=True)
    json.dump(out, open(f'certs2_{sys.argv[1]}_{sys.argv[2]}.json', 'w'))
