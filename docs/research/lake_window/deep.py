import sys, math
from win2 import gen, run
m = int(sys.argv[1]); b = int(sys.argv[2]); L = int(sys.argv[3]); al = [float(x) for x in sys.argv[4].split('/')]
gaps = []
for j in range(L): gaps.append(max(1, int(round(al[j % len(al)]*len(gen(m, b, gaps))))))
Ts = []
for l in range(1, L+1):
    T, out = run(gen(m, b, gaps[:l])); Ts.append(T)
    ms = [((Rj-Ri-D)/D if Rj is not None else -9, D) for D, Ri, Rj, d in out if D > 8]
    print(l, 'len', len(gen(m, b, gaps[:l])), 'T', T, 'min mu', None if not ms else round(min(ms)[0], 3), 'turn D values', sorted(set(d for _, d in ms))[-3:], flush=True)
print('gaps', gaps, 'ratios', [round(Ts[i+1]/Ts[i], 3) for i in range(len(Ts)-1)])
