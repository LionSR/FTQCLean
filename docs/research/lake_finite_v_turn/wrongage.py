import sys, numpy as np
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lake_conjecture2'))
from gaps import run
n = 6
def inf_dir(A, i):
    dl = A[i] - A[i-1] if i > 0 else None; dr = A[i+1] - A[i] if i+1 < len(A) else None
    if dr is not None and (dl is None or dr < dl): return 1, dr
    if dl is not None and (dr is None or dl < dr): return -1, dl
    return 0, dl
for l in [4, 5]:
    for v in [6, 11, 20]:
        frames = run(n, l, v)
        # identity tracking: anyon id -> position; neighbours by id
        ids = {x: k for k, x in enumerate(frames[0][0])}; nxt = len(ids)
        last_change = {k: 0 for k in ids.values()}
        prev_nb = {}
        worst = 0.0; worst_abs = 0; cnt = 0
        for t in range(len(frames)-1):
            A = frames[t][0]; B = frames[t+1][0]; Bset = set(B)
            idl = [ids[x] for x in A]
            for i, x in enumerate(A):
                k = idl[i]; nb = (idl[i-1] if i > 0 else None, idl[i+1] if i+1 < len(A) else None)
                if prev_nb.get(k) != nb: last_change[k] = t
                prev_nb[k] = nb
                d, dist = inf_dir(A, i)
                act = next((m for m in (1, 0, -1) if x + m in Bset), None)
                if act is not None and d != 0 and act == -d:
                    cnt += 1
                    age = t - last_change[k]
                    worst = max(worst, (age + 1) / max(1.0, dist / v)); worst_abs = max(worst_abs, age)
            # propagate ids
            newids = {}
            for i, x in enumerate(A):
                act = next((m for m in (1, 0, -1) if x + m in Bset and x + m not in newids), None)
                if act is not None: newids[x + act] = idl[i]
            for y in B:
                if y not in newids: newids[y] = nxt; last_change[nxt] = t + 1; nxt += 1
            ids = newids
        print(f'l={l} v={v}: opposite moves {cnt}; max (age+1)/(dist/v) = {worst:.2f}; max age = {worst_abs}')
