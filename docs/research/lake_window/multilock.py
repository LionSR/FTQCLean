# Hand-seeded multi-lock test: island [0, w) with the Lean counterexample's stale fields
# (m+ = 2N+1+floor(r/v), m- = 2N+2-floor(r/v)) everywhere; lifetime of the island as a function of w.
# w = v+1 is the single lock; wider islands need D >= 2 parallel chains to stay locked.
import sys, os, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lake_conjecture2'))
from sim1d import step_messages, feedback
def life(v, w, Nst, tmax=2000):
    off = 4*Nst + 50; L = 2*off + w + 50
    err = np.zeros(L, int); err[off:off+w] = 1; a = (err + np.roll(err, 1)) % 2
    mp = np.array([max(0, 2*Nst + 1 + (i-off)//v) for i in range(L)]); mm = np.array([max(0, 2*Nst + 2 - (i-off)//v) for i in range(L)])
    mp[off+1] = 1
    for t in range(tmax):
        if not a.any(): return t
        for _ in range(v): mp, mm = step_messages(a, mp, mm, 10**9)
        a, e = feedback(a, mp, mm)
    return tmax
for v in [3, 4, 6]:
    print('v', v, ' '.join(f'w={w}:{[life(v, w, N) for N in (10, 40)]}' for w in [v+1, 2*v+1, 2*v+2, 3*v+2, 4*v]))
