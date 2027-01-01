# v = inf decisions of the window family: relative margin r = |dl - dr| / max(dl, dr) at every
# decision whose two neighbours have been the same for at least age >= max(dl, dr)/vref + 2 steps
# (i.e. outside start-up and ghost transients at speed vref). Prints the minimum per vref.
import sys
from late_win import pat
al = [float(x) for x in sys.argv[1].split('/')]; l = int(sys.argv[2])
p = list(pat(2, 3, l, al)); E = set(i for i, x in enumerate(p) if x); t = 0
A = sorted(e for e in E | {x+1 for x in E} if (e in E) != ((e-1) in E))
ids = {x: k for k, x in enumerate(A)}; nid = len(A); last = {k: 0 for k in ids.values()}; pnb = {}
recs = []
while A:
    fl = set(); mv = {}
    for i, x in enumerate(A):
        k = ids[x]; nb = (ids[A[i-1]] if i else None, ids[A[i+1]] if i+1 < len(A) else None)
        if pnb.get(k) != nb: last[k] = t
        pnb[k] = nb
        dl = x-A[i-1] if i > 0 else None; dr = A[i+1]-x if i+1 < len(A) else None
        if dl and dr: recs.append((abs(dl-dr)/max(dl, dr), t-last[k], max(dl, dr), t, dl, dr))
        if dr is not None and (dl is None or dr < dl): fl.add(x); mv[x] = 1
        elif dl is not None and (dr is None or dl < dr): fl.add(x-1); mv[x] = -1
        else: mv[x] = 0
    E ^= fl; B = sorted(e for e in E | {x+1 for x in E} if (e in E) != ((e-1) in E)); Bs = set(B); new = {}
    for x in A:
        if x+mv[x] in Bs and x+mv[x] not in new: new[x+mv[x]] = ids[x]
    for y in B:
        if y not in new: new[y] = nid; last[nid] = t+1; nid += 1
    ids = new; A = B; t += 1
for vref in [int(a) for a in sys.argv[3].split(",")]:
    ok = [r for r in recs if r[1] >= r[2]/vref + 2 and r[2] > vref]
    ok.sort(); print('vref', vref, 'min margin', [tuple(round(z, 3) if isinstance(z, float) else z for z in r) for r in ok[:3]])
print('ties overall (dl = dr):', sum(1 for r in recs if r[0] == 0))
from collections import Counter
print('tie distances:', sorted(Counter(r[4] for r in recs if r[0] == 0).items()))
