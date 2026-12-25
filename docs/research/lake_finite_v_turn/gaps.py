import sys, numpy as np
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lake_conjecture2'))
from sim1d import step_messages, feedback
from gerrymander import pattern
def run(n, l, v):
    pat = pattern(n, l); r = len(pat); pad = 2*r + 50
    L = r + 2*pad
    err = np.zeros(L, int); err[pad:pad+r] = pat
    an = (err + np.roll(err, 1)) % 2
    mp = np.zeros(L, int); mm = np.zeros(L, int)
    frames = []
    while an.any():
        A = list(np.nonzero(an)[0])
        for _ in range(v): mp, mm = step_messages(an, mp, mm, L)
        an2, e = feedback(an, mp, mm)
        frames.append((A, err.copy()))
        err = err ^ e
        an = an2
    return frames
def analyze(frames, v):
    # gaps: adjacent anyons x<y with no error edges in [x, y)
    gaps = {}  # id -> dict
    active = {}  # (x,y) -> id
    nid = 0
    res = []
    for t in range(len(frames)-1):
        A, err = frames[t]; B, _ = frames[t+1]
        Bset = set(B)
        cur = {}
        for i in range(len(A)-1):
            x, y = A[i], A[i+1]
            if err[x:y].any(): continue
            # link to previous gap
            gid = None
            for (px, py), g in active.items():
                if abs(px-x) <= 1 and abs(py-y) <= 1: gid = g; break
            if gid is None:
                gid = nid; nid += 1; gaps[gid] = {'birth': t, 'D0': y-x, 'rec': []}
            cur[(x, y)] = gid
            # moves: x' in B near x
            dx = next((d for d in (1, 0, -1) if x+d in Bset), None)
            dy = next((d for d in (-1, 0, 1) if y+d in Bset), None)
            if dx == -1 or dy == 1: gaps[gid]['rec'].append(t)
        active = cur
    worst = 0; late = 0; cnt = 0
    for g in gaps.values():
        if g['rec']:
            cnt += 1
            rel = (g['rec'][-1] - g['birth'] + 1) / max(1.0, g['D0']/v)
            worst = max(worst, rel)
            # late recessions: recession after a quiet window of R steps
            R = int(np.ceil((g['D0']+1)/(v-1))) + 1
            recs = g['rec']
            for a_, b_ in zip(recs, recs[1:]):
                if b_ - a_ > R: late += 1
    return len(gaps), cnt, worst, late
for v in [int(a) for a in sys.argv[2:]]:
    l = int(sys.argv[1])
    print('l', l, 'v', v, '(gaps, gaps with recession, max (last rec - birth)/(D0/v), late recessions):', analyze(run(6, l, v), v))
