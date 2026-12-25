# Longest back-and-forth oscillation (direction flips every step) of any anyon, and longest
# lifetime of a two-anyon island of width <= v + 2, in runs from trivial messages on i.i.d. noise.
import sys, os, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lake_conjecture2'))
from sim1d import step_messages, feedback
v = int(sys.argv[1]); p = float(sys.argv[2]); L = int(sys.argv[3]); n = int(sys.argv[4]); rng = np.random.default_rng(5)
best = 0
for _ in range(n):
    pad = 4*L; N = L + 2*pad; err = np.zeros(N, int); err[pad:pad+L] = (rng.random(L) < p).astype(int)
    a = (err + np.roll(err, 1)) % 2; mp = np.zeros(N, int); mm = np.zeros(N, int)
    prevdir = {}; streak = {}
    t = 0
    while a.any() and t < 10*L:
        for _ in range(v): mp, mm = step_messages(a, mp, mm, 10**9)
        A = np.nonzero(a)[0]; a2, e = feedback(a, mp, mm); B = set(np.nonzero(a2)[0].tolist())
        nd = {}; ns = {}
        for x in A:
            d = 1 if e[x] == 1 else (-1 if e[x-1] == 1 else 0)
            y = x + d
            if d != 0 and y in B:
                s = streak.get(x, 0) + 1 if prevdir.get(x, 0) == -d else 1
                nd[y] = d; ns[y] = s; best = max(best, s)
        prevdir, streak = nd, ns; a = a2; t += 1
print(f'v={v} p={p} L={L} n={n}: longest alternating streak = {best}')
