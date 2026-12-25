import sys, os, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lake_conjecture2'))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lake_finite_v_turn'))
from sim1d import step_messages, feedback
from late_win import pat as wpat
from gerrymander import pattern as lpat
def run(p0, v):
    L = len(p0); pad = 2*L + 50; N = L + 2*pad
    err = np.zeros(N, int); err[pad:pad+L] = p0
    a = (err + np.roll(err, 1)) % 2; mp = np.zeros(N, int); mm = np.zeros(N, int); t = 0; bad = 0; moves = 0; lk = 0
    while a.any():
        for _ in range(v): mp, mm = step_messages(a, mp, mm, 10**9)
        A = np.nonzero(a)[0]; a2, e = feedback(a, mp, mm)
        for i, x in enumerate(A):
            dl = x - A[i-1] if i > 0 else None; dr = A[i+1] - x if i+1 < len(A) else None
            if not (e[x] == 1 or e[x-1] == 1) or dl is None or dr is None: continue
            moves += 1
            own = lambda m, d: m != 0 and m <= d*(v+1)/(v-1) + 2
            ol, orr = own(mp[x], dl), own(mm[x], dr)
            if not ol or not orr: lk += 1
            if not ol and not orr: bad += 1
        a = a2; t += 1
    return t, moves, lk, bad
for name, p0 in [('window l=8', wpat(2, 3, 8, [0.26, 0.08])), ('Lake n=6 l=4', np.array(lpat(6, 4)))]:
    for v in [3, 6, 11]:
        print(name, 'v', v, '(T, moves, moves with a non-own side, moves with no own side):', run(p0, v), flush=True)
