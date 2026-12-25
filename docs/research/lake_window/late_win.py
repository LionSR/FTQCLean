# Late wrong moves (as in lake_finite_v_turn/late.py) for the window family
# O_0 = 1^b, O_{j+1} = O_j 0^{G_j} O_j, G_j = round(alpha_{j mod 2} * |O_j|).
import sys, os, time, numpy as np
here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, '..', 'lake_finite_v_turn')); sys.path.insert(0, here)
import late
from win2 import gen
def pat(m, b, l, al):
    gaps = []
    for j in range(l): gaps.append(max(1, int(round(al[j % len(al)]*len(gen(m, b, gaps))))))
    return np.array(gen(m, b, gaps))
if __name__ == '__main__':
    al = [float(x) for x in sys.argv[1].split('/')]
    for l in [int(a) for a in sys.argv[2].split(',')]:
        for v in [int(a) for a in sys.argv[3].split(',')]:
            late.pat = lambda n, l_, c: pat(2, 3, l_, al)
            t0 = time.time(); T, cnt, lt, w = late.check(0, l, 0, v)
            print(f'alpha={al} l={l} v={v}: T={T} wrong={cnt} late={lt} max ratio={w:.2f} ({time.time()-t0:.0f}s)', flush=True)
