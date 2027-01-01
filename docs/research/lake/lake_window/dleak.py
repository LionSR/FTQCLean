# Search for a double leak from trivial messages: a moving anyon whose readings on BOTH sides are
# neither 0-with-no-neighbour nor within the retardation band of the current neighbour.
import sys, os, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lake_conjecture2'))
from sim1d import step_messages, feedback
def check(err, v):
    N = len(err); a = (err + np.roll(err, 1)) % 2; mp = np.zeros(N, int); mm = np.zeros(N, int); t = 0; hits = []
    while a.any() and t < 4*N:
        for _ in range(v): mp, mm = step_messages(a, mp, mm, 10**9)
        A = np.nonzero(a)[0]; a2, e = feedback(a, mp, mm)
        for i, x in enumerate(A):
            if i == 0 or i+1 == len(A): continue
            dl = x - A[i-1]; dr = A[i+1] - x
            if not (e[x] == 1 or e[x-1] == 1): continue
            own = lambda m, d: m != 0 and m <= d*(v+1)/(v-1) + 2
            if not own(mp[x], dl) and not own(mm[x], dr) and t*v >= max(dl, dr): hits.append((t, x, dl, dr, mp[x], mm[x]))
        a = a2; t += 1
    return hits
rng = np.random.default_rng(int(sys.argv[2])); v = int(sys.argv[1]); found = 0
for trial in range(int(sys.argv[3])):
    w = rng.integers(10, 80); N = 3*w
    err = np.zeros(N, int)
    kind = rng.integers(3)
    if kind == 0: err[w:2*w] = (rng.random(w) < rng.uniform(0.2, 0.8)).astype(int)
    else:
        # runs with random spans and gaps
        pos = w
        while pos < 2*w:
            s = rng.integers(1, 12); g = rng.integers(1, 3*v+4); err[pos:min(pos+s, 2*w)] = 1; pos += s + g
    h = check(err, v)
    if h: found += 1; print('found', h[:3], ''.join(map(str, err[w:2*w]))); break
print('v', v, 'trials', trial+1, 'found', found)
