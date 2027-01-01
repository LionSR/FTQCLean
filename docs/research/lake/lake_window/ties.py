# v = inf: smallest relative margin |dl - dr| / min(dl, dr) over all decisions with min(dl, dr) >= dmin,
# excluding the first steps after a neighbourhood change (age <= min/vref): those are transients.
import sys
from win2 import gen
from late_win import pat
al = [float(x) for x in sys.argv[1].split('/')]; l = int(sys.argv[2]); dmin = int(sys.argv[3])
p = list(pat(2, 3, l, al)); E = set(i for i, x in enumerate(p) if x); t = 0; worst = []
A = sorted(e for e in E | {x+1 for x in E} if (e in E) != ((e-1) in E))
while A:
    fl = set()
    for i, x in enumerate(A):
        dl = x-A[i-1] if i > 0 else None; dr = A[i+1]-x if i+1 < len(A) else None
        if dl and dr and min(dl, dr) >= dmin: worst.append((abs(dl-dr)/min(dl, dr), t, dl, dr))
        if dr is not None and (dl is None or dr < dl): fl.add(x)
        elif dl is not None and (dr is None or dl < dr): fl.add(x-1)
    E ^= fl; A = sorted(e for e in E | {x+1 for x in E} if (e in E) != ((e-1) in E)); t += 1
worst.sort(); print(worst[:8]); print('ties', sum(1 for w in worst if w[0] == 0))
