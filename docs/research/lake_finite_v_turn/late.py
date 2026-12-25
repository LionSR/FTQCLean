# Late wrong moves on the family S(O) = O^{n-1} 0^{round(c|O|)} at finite v.
# A wrong move is a move opposite to the v=inf rule; its age is the time since the anyon's
# neighbour pair last changed; it is late if (age+1) > 3*dist/v (dist = distance to the nearer
# neighbour), i.e. well beyond the light-crossing transient.
import sys, os, time, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lake_conjecture2'))
from sim1d import step_messages, feedback
def pat(n, l, c):
    op = np.array([1])
    for _ in range(l):
        op = np.concatenate([np.tile(op, n-1), np.zeros(max(1, int(round(c*len(op)))), int)])
    return op
def inf_dir(A, i):
    dl = A[i]-A[i-1] if i > 0 else None; dr = A[i+1]-A[i] if i+1 < len(A) else None
    if dr is not None and (dl is None or dr < dl): return 1, dr
    if dl is not None and (dr is None or dl < dr): return -1, dl
    return 0, min(d for d in (dl, dr) if d is not None) if (dl or dr) else 0
def check(n, l, c, v):
    p = pat(n, l, c); r = len(p); pad = 2*r+50; L = r+2*pad
    err = np.zeros(L, int); err[pad:pad+r] = p
    an = (err+np.roll(err, 1)) % 2; mp = np.zeros(L, int); mm = np.zeros(L, int)
    A = list(np.nonzero(an)[0]); ids = {x: k for k, x in enumerate(A)}; nxt = len(ids)
    last = {k: 0 for k in ids.values()}; pnb = {}
    t = 0; cnt = 0; late = 0; worst = 0.0
    while A:
        for _ in range(v): mp, mm = step_messages(an, mp, mm, L)
        an2, e = feedback(an, mp, mm); err ^= e
        B = list(np.nonzero(an2)[0]); Bs = set(B); idl = [ids[x] for x in A]
        for i, x in enumerate(A):
            k = idl[i]; nb = (idl[i-1] if i else None, idl[i+1] if i+1 < len(A) else None)
            if pnb.get(k) != nb: last[k] = t
            pnb[k] = nb
            d, dist = inf_dir(A, i)
            act = next((m for m in (1, 0, -1) if x+m in Bs), None)
            if act is not None and d != 0 and act == -d:
                cnt += 1; rat = (t-last[k]+1)/max(1.0, dist/v); worst = max(worst, rat)
                if rat > 3: late += 1
        new = {}
        for i, x in enumerate(A):
            act = next((m for m in (1, 0, -1) if x+m in Bs and x+m not in new), None)
            if act is not None: new[x+act] = idl[i]
        for y in B:
            if y not in new: new[y] = nxt; last[nxt] = t+1; nxt += 1
        ids = new; A = B; an = an2; t += 1
    return t, cnt, late, worst
if __name__ == '__main__':
    n = 6
    for l in [int(a) for a in sys.argv[1].split(',')]:
        for c in [float(a) for a in sys.argv[2].split(',')]:
            for v in [int(a) for a in sys.argv[3].split(',')]:
                t0 = time.time(); T, cnt, late, w = check(n, l, c, v)
                print(f'l={l} c={c} v={v}: T={T} wrong={cnt} late={late} max ratio={w:.2f} ({time.time()-t0:.0f}s)', flush=True)
