# Runs from trivial messages on i.i.d. noise (line, padded). For every anyon move, classify each
# reading: 'own' if it is within the retardation band of the current neighbour on that side,
# 'leak' if larger, 'none' if 0 (and there is a neighbour). Count moves decided with no 'own'
# reading (both sides leak/none) and the longest run of such moves for one anyon.
import sys, os, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lake_conjecture2'))
from sim1d import step_messages, feedback
def trial(rng, L, p, v):
    pad = 4*L; N = L + 2*pad
    err = np.zeros(N, int); err[pad:pad+L] = (rng.random(L) < p).astype(int)
    a = (err + np.roll(err, 1)) % 2; mp = np.zeros(N, int); mm = np.zeros(N, int)
    t = 0; bad = 0; moves = 0; streak = {}; longest = 0; badlate = 0
    while a.any() and t < 20*L:
        for _ in range(v): mp, mm = step_messages(a, mp, mm, 10**9)
        A = np.nonzero(a)[0]
        a2, e = feedback(a, mp, mm)
        B = set(np.nonzero(a2)[0].tolist())
        for i, x in enumerate(A):
            dl = x - A[i-1] if i > 0 else None; dr = A[i+1] - x if i+1 < len(A) else None
            moved = e[x] == 1 or e[x-1] == 1
            if not moved: continue
            moves += 1
            def own(m, d):
                return d is not None and m != 0 and m <= d*(v+1)/(v-1) + 2
            if not own(mp[x], dl) and not own(mm[x], dr) and (dl is not None and dr is not None):
                bad += 1; s = streak.get(x, 0) + 1; streak[x] = s; longest = max(longest, s)
                if dl < v or dr < v: badlate += 1
        a = a2; t += 1
    return t, moves, bad, longest
v = int(sys.argv[1]); p = float(sys.argv[2]); L = int(sys.argv[3]); n = int(sys.argv[4])
rng = np.random.default_rng(1)
tot = [0, 0, 0]; lg = 0; tm = 0
for _ in range(n):
    t, m, b, lo = trial(rng, L, p, v); tot[0] += m; tot[1] += b; lg = max(lg, lo); tm = max(tm, t)
print(f'v={v} p={p} L={L} trials={n}: moves={tot[0]} moves with no own reading={tot[1]} longest streak={lg} max T={tm}')
