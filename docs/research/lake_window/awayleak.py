# Moves AWAY from the nearer neighbour caused by a leaked (non-own) reading on that side, in runs
# from trivial messages: count, and longest run of such moves by one anyon (consecutive steps).
import sys, os, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lake_conjecture2'))
from sim1d import step_messages, feedback
v = int(sys.argv[1]); p = float(sys.argv[2]); L = int(sys.argv[3]); n = int(sys.argv[4]); rng = np.random.default_rng(11)
cnt = 0; longest = 0; moves = 0; per2 = 0
for _ in range(n):
    pad = 4*L; N = L + 2*pad; err = np.zeros(N, int); err[pad:pad+L] = (rng.random(L) < p).astype(int)
    a = (err + np.roll(err, 1)) % 2; mp = np.zeros(N, int); mm = np.zeros(N, int); streak = {}; t = 0; ev = []
    while a.any() and t < 10*L:
        for _ in range(v): mp, mm = step_messages(a, mp, mm, 10**9)
        A = np.nonzero(a)[0]; a2, e = feedback(a, mp, mm); B = set(np.nonzero(a2)[0].tolist()); ns = {}
        own = lambda m, d: m != 0 and m <= d*(v+1)/(v-1) + 2
        for i, x in enumerate(A):
            d = 1 if e[x] == 1 else (-1 if e[x-1] == 1 else 0)
            if d == 0: continue
            moves += 1
            dl = x - A[i-1] if i > 0 else None; dr = A[i+1] - x if i+1 < len(A) else None
            # nearer neighbour side and whether the move is away from it
            if dl is not None and (dr is None or dl < dr): near, rd, nd = -1, mp[x], dl
            elif dr is not None and (dl is None or dr < dl): near, rd, nd = 1, mm[x], dr
            else: continue
            if d == -near and rd != 0 and not own(rd, nd):
                ev.append((t, x)); cnt += 1; s = streak.get(x, 0) + 1; longest = max(longest, s)
                if x + d in B: ns[x + d] = s
        streak = ns; a = a2; t += 1
    per2 += sum(1 for (t1, x1) in ev for (t2, x2) in ev if t2 == t1 + 2 and abs(x2 - x1) <= 2)
print(f'v={v} p={p}: moves={moves}, away-moves caused by a nonzero leaked reading on the near side={cnt}, longest consecutive={longest}, period-2 recurrences={per2}')
