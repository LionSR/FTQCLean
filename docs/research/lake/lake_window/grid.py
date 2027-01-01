import sys, itertools, math
from win2 import gen, run
m = int(sys.argv[1]); b = int(sys.argv[2]); L = int(sys.argv[3]); p = int(sys.argv[4])
vals = [float(x) for x in sys.argv[5].split(',')]
res = []
for al in itertools.product(vals, repeat=p):
    gaps = []
    for j in range(L): gaps.append(max(1, int(round(al[j % p]*len(gen(m, b, gaps))))))
    T, out = run(gen(m, b, gaps))
    ms = [(Rj-Ri-D)/D if Rj is not None else -9 for D, Ri, Rj, d in out if D > 8]
    mn = min(ms) if ms else None
    T0, _ = run(gen(m, b, gaps[:L-p]), False)
    ex = math.log(T/T0)/(p*math.log(m))
    if mn is not None and mn > 0: print(al, 'mu', round(mn, 3), 'exp', round(ex, 3), 'T', T, gaps, flush=True)
print('done')
