"""Rigorous-threshold estimate for MWPM on Fowler's circuit (library link rates,
FT/Surface/FowlerCircuit/LinkRates.lean, h = p, basis Z, bulk).  Failure needs a path of length m >= d
between the boundaries with (unweighted MWPM) >= m/2 faulty links, or (weighted MWPM,
log-likelihood weights) faulty weight >= half.  Union bound: sum over walks of prod_e f_e with
  weighted:   f_e = 2 sqrt(eps_e (1 - eps_e)) ~ 2 sqrt(r_e p)       (Bhattacharyya)
  unweighted: f_e = 1/t + t eps_e, one global t > 0                 (indicator <= t^(2|S|-m))
The walk sum grows like lambda^m, lambda = spectral radius of a transfer matrix over walks
avoiding loops of length <= k (k = 1: non-backtracking).  Threshold: lambda < 1."""
import numpy as np, itertools, scipy.sparse as sp, scipy.sparse.linalg as sla
from fractions import Fraction as F

dirs = {(0,1,0):F(72,15),(1,0,0):F(72,15),(0,0,1):F(48,15),(1,0,1):F(16,15),
        (1,-1,1):F(8,15),(1,1,0):F(8,15)}
D = []
for d, r in dirs.items():
    D.append((d, float(r))); D.append((tuple(-x for x in d), float(r)))

def radius(weights, k):
    """growth rate of sum over walks of prod weights, forbidding returns to a vertex within the
    last k steps (k=1: non-backtracking).  States: last k steps."""
    n = len(D)
    if k == 1:
        M = np.zeros((n, n))
        for i, (d, _) in enumerate(D):
            for j, (e, _) in enumerate(D):
                if tuple(a + b for a, b in zip(d, e)) != (0, 0, 0): M[i, j] = weights[j]
        return max(abs(np.linalg.eigvals(M)))
    states = {}
    for seq in itertools.product(range(n), repeat=k):
        pos = [(0,0,0)]
        ok = True
        for s in seq:
            p = tuple(a + b for a, b in zip(pos[-1], D[s][0]))
            if p in pos: ok = False; break
            pos.append(p)
        if ok: states[seq] = len(states)
    rows, cols, vals = [], [], []
    for seq, i in states.items():
        # positions relative to the current end
        pos = [(0,0,0)]
        for s in reversed(seq):
            pos.append(tuple(a - b for a, b in zip(pos[-1], D[s][0])))
        for j in range(n):
            new = D[j][0]
            if new in pos[1:] or new == (0,0,0): continue
            nxt = seq[1:] + (j,)
            if nxt in states:
                rows.append(states[nxt]); cols.append(i); vals.append(weights[j])
    M = sp.csr_matrix((vals, (rows, cols)), shape=(len(states), len(states)))
    return abs(sla.eigs(M, k=1, which='LM', return_eigenvectors=False)[0])

def threshold(kind, k):
    lo, hi = 1e-6, 1e-2
    for _ in range(50):
        p = (lo * hi) ** 0.5
        if kind == 'weighted':
            w = [2 * np.sqrt(r * p * (1 - r * p)) for _, r in D]
            lam = radius(w, k)
        else:
            lam = min(radius([1 / t + t * r * p for _, r in D], k)
                      for t in np.geomspace(1, 1e3, 60))
        if lam < 1: lo = p
        else: hi = p
    return lo

if __name__ == "__main__":
    print("Fowler's argument, max line rate 4.8p (library), 11 choices: p <", 1 / (484 * 4.8))
    print("Fowler's printed: line rate 2.8p: p <", 1 / (484 * 2.8))
    for k in [1, 2, 3, 4]:
        print(f"k={k}: weighted MWPM threshold > {threshold('weighted', k):.3e}", flush=True)
    for k in [1, 2]:
        print(f"k={k}: unweighted MWPM threshold > {threshold('unweighted', k):.3e}", flush=True)
