import sys, numpy as np
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lake_conjecture2'))
from gaps import run
n = 6
for l in [3, 4, 5]:
    for v in [3, 6, 11, 20]:
        if l == 5 and v < 6: continue
        frames = run(n, l, v)
        active = {}; nid = 0; gaps = {}
        for t in range(len(frames)-1):
            A, err = frames[t]; B, _ = frames[t+1]; Bset = set(B); cur = {}
            for i in range(len(A)-1):
                x, y = A[i], A[i+1]
                if err[x:y].any(): continue
                gid = None
                for (px, py), g in active.items():
                    if abs(px-x) <= 1 and abs(py-y) <= 1: gid = g; break
                if gid is None:
                    gid = nid; nid += 1; gaps[gid] = {'birth': t, 'D0': y-x, 'far': (x-A[i-1] if i>0 else 10**9, A[i+2]-y if i+2<len(A) else 10**9), 'rec': []}
                cur[(x, y)] = gid
                dx = next((d for d in (1, 0, -1) if x+d in Bset), None)
                dy = next((d for d in (-1, 0, 1) if y+d in Bset), None)
                if dx == -1 or dy == 1: gaps[gid]['rec'].append(t)
            active = cur
        late_birth = [g for g in gaps.values() if g['birth'] > 0]
        rec_late = sum(1 for g in late_birth if g['rec'])
        early = [g for g in gaps.values() if g['birth'] == 0 and g['rec']]
        legit = sum(1 for g in early if min(g['far']) < g['D0'])   # far side nearer: recession also at v = inf
        span = max(((max(g['rec']) + 1) - g['D0']/v for g in early), default=0)
        print(f'l={l} v={v}: gaps born later {len(late_birth)}, of which receding {rec_late}; '
              f'start-up gaps receding {len(early)} (far side nearer: {legit}); '
              f'max (last recession+1 - D0/v) = {span:.2f}')
