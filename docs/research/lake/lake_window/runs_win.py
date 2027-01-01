import sys
from late_win import pat
from win2 import gen
al = [float(x) for x in sys.argv[1].split('/')]; l = int(sys.argv[2])
gaps = []
for j in range(l): gaps.append(max(1, int(round(al[j % 2]*len(gen(2, 3, gaps))))))
print('gaps', gaps, 'lens', [len(gen(2, 3, gaps[:j])) for j in range(l+1)])
p = list(pat(2, 3, l, al)); E = set(i for i, x in enumerate(p) if x); t = 0; prev = None
def runs(E):
    R = []
    for e in sorted(E):
        if R and R[-1][1] == e: R[-1][1] = e+1
        else: R.append([e, e+1])
    return R
while E:
    R = runs(E)
    if prev is None or len(R) != prev:
        print(t, len(R), 'first runs', [tuple(r) for r in R[:4]], 'spans', sorted(set(r[1]-r[0] for r in R)), 'gaps', sorted(set(R[i+1][0]-R[i][1] for i in range(len(R)-1))))
    prev = len(R)
    A = sorted(e for e in E | {x+1 for x in E} if (e in E) != ((e-1) in E)); fl = set()
    for i, x in enumerate(A):
        dl = x-A[i-1] if i > 0 else None; dr = A[i+1]-x if i+1 < len(A) else None
        if dr is not None and (dl is None or dr < dl): fl.add(x)
        elif dl is not None and (dr is None or dl < dr): fl.add(x-1)
    E ^= fl; t += 1
print('T', t)
