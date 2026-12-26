import sys, numpy as np
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lake_conjecture2'))
from sim1d import step_messages, feedback
rng = np.random.default_rng(int(sys.argv[2]))
v = int(sys.argv[1])
found = 0; best = 0
for trial in range(4000):
    D = int(rng.integers(v-2, 3*v+4)); s = int(rng.integers(3*D, 5*D))
    pad = 3*s + 20
    X = pad + s; Y = X + D; a = X - s; b = Y + s; L = b + pad
    err = np.zeros(L, int); err[a:X] = 1; err[Y:b] = 1
    an = (err + np.roll(err, 1)) % 2
    # random stale message state near the pair (arbitrary history)
    mp = np.zeros(L, int); mm = np.zeros(L, int)
    lo, hi = a, b+1
    mp[lo:hi] = rng.integers(0, 3*s, hi-lo); mm[lo:hi] = rng.integers(0, 3*s, hi-lo)
    gaps = []
    for t in range(4*D + 40):
        A = np.nonzero(an)[0]
        if len(A) != 4: break
        gaps.append(A[2]-A[1])
        for _ in range(v): mp, mm = step_messages(an, mp, mm, L)
        an, _ = feedback(an, mp, mm)
    # measure: number of steps after 2*s/v (stale cleared? no - messages persist) where the gap did not shrink by 2
    g = np.array(gaps)
    if len(g) > 10:
        bad = int(np.sum(np.diff(g) > -2))
        if bad > best: best = bad; bestinfo = (D, s, len(g), g[:30].tolist())
print('v', v, 'max non-closing steps', best, bestinfo if best else '')
