import sys, numpy as np
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lake_conjecture2'))
from gaps import run
n = 6
def inf_dir(A, i):
    dl = A[i] - A[i-1] if i > 0 else None; dr = A[i+1] - A[i] if i+1 < len(A) else None
    if dr is not None and (dl is None or dr < dl): return 1, dr
    if dl is not None and (dr is None or dl < dr): return -1, dl
    return 0, dl
for l in [3, 4, 5]:
    for v in [3, 6, 11, 20]:
        if l == 5 and v < 6: continue
        frames = run(n, l, v)
        wrong = 0; opp = 0; worst_age = 0.0; nbr_since = {}
        for t in range(len(frames)-1):
            A = frames[t][0]; Bset = set(frames[t+1][0])
            for i, x in enumerate(A):
                d, dist = inf_dir(A, i)
                nb = (A[i-1] if i > 0 else None, A[i+1] if i+1 < len(A) else None)
                key = x
                # age: steps since the nearest-neighbour target last changed, tracked loosely by target side
                act = next((m for m in (1, 0, -1) if x + m in Bset), None)
                if act is None: continue
                if act != d:
                    wrong += 1
                    if act == -d and d != 0: opp += 1
        print(f'l={l} v={v}: anyon-steps deviating from the v=inf rule {wrong}, of which moving opposite {opp}')
