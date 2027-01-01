# Shadow-LP certificates excluding ((n, K >= 2, d)) codes (r = n - 1) for given d and n range.
import sys, json, math
from math import comb
import numpy as np
from scipy.optimize import linprog
from certs import kraw, weights

def check(n, r, wB, wS, d):
    w = weights(n, r, wB, wS)
    return (all(x >= 0 for x in wS) and all(wB[j] <= 0 for j in range(d, n + 1))
            and all(w[i] >= 0 for i in range(1, n + 1)) and w[0] > 0)

def find(n, r, d):
    N = n + 1
    cols = [[kraw(n, j, i) - (2 ** r if i == j else 0) for i in range(N)] for j in range(N)] + \
           [[-((-1) ** i) * kraw(n, j, i) for i in range(N)] for j in range(N)]
    nv = len(cols); cs = [max(1, max(abs(c) for c in col)) for col in cols]
    M = np.array([[cols[v][i] / cs[v] for v in range(nv)] for i in range(N)])
    bounds = [((-1, 1) if j < d else (-1, 0)) for j in range(N)] + [(0, 1)] * N
    A = [np.append(-M[i], 1.0) for i in range(1, N)] + [np.append(-M[0], 1.0)]
    res = linprog(np.append(np.zeros(nv), -1.0), A_ub=np.array(A), b_ub=np.zeros(len(A)),
                  bounds=bounds + [(None, 1)], method='highs')
    if res.status != 0 or -res.fun <= 1e-12: return None
    x = res.x[:nv]; Lc = math.lcm(*cs)
    for p in range(4, 80, 2):
        v = [int(round(x[t] * 10 ** p)) for t in range(nv)]
        wB = [v[j] * (Lc // cs[j]) for j in range(N)]; wS = [v[N + j] * (Lc // cs[N + j]) for j in range(N)]
        if check(n, r, wB, wS, d):
            g = 0
            for y in wB + wS: g = math.gcd(g, abs(y))
            return [y // g for y in wB], [y // g for y in wS]
    return 'round-fail'

d, lo, hi, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]
res = {}
for n in range(lo, hi + 1):
    c = find(n, n - 1, d)
    if isinstance(c, tuple):
        res[n] = dict(wB=[(j, v) for j, v in enumerate(c[0]) if v], wS=[(j, v) for j, v in enumerate(c[1]) if v])
        print(n, 'ok', 'max digits', max(len(str(abs(v))) for _, v in res[n]['wB'] + res[n]['wS']), flush=True)
    else: print(n, 'FAIL', c, flush=True)
json.dump(res, open(out, 'w'))
