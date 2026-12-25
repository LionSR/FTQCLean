# Route (a) checker, v = inf. Pattern: O_0 = 1^b; O_{j+1} = O_j (0^{G_j} O_j)^{m-1}, G_j = gaps[j].
# For every end x that recedes across an error-free gap and later turns: rungs = distances to the
# sources whose stale signals x reads after the merge (every other far-side anyon, starting with the
# nearest, in the configuration just before the merge). R_i < D < R_{i+1}; margin mu = (R_{i+1}-R_i-D)/D.
import math
def gen(m, b, gaps):
    op = [1]*b
    for G in gaps:
        new = list(op)
        for _ in range(m-1): new += [0]*G + op
        op = new
    return op
def run(p, turns_on=True):
    E = set(i for i, x in enumerate(p) if x)
    A = sorted(e for e in E | {x+1 for x in E} if (e in E) != ((e-1) in E))
    ids = {x: k for k, x in enumerate(A)}; nid = len(A); state = {}; out = []; t = 0
    while A:
        fl = set(); mv = {}
        for i, x in enumerate(A):
            dl = x-A[i-1] if i > 0 else None; dr = A[i+1]-x if i+1 < len(A) else None
            if dr is not None and (dl is None or dr < dl): fl.add(x); mv[x] = 1
            elif dl is not None and (dr is None or dl < dr): fl.add(x-1); mv[x] = -1
            else: mv[x] = 0
        if turns_on:
            for i, x in enumerate(A):
                k = ids[x]
                for side in (1, -1):
                    j = i+side
                    if not (0 <= j < len(A)): continue
                    y = A[j]; lo, hi = min(x, y), max(x, y)
                    if any(e in E for e in range(lo, hi)): continue
                    st = state.get((k, side))
                    far = [abs(A[q]-x) for q in range(i-side, -1 if side == 1 else len(A), -2*side)] if True else []
                    far = [abs(A[q]-x) for q in (range(i-1, -1, -2) if side == 1 else range(i+1, len(A), 2))]
                    if mv[x] == -side:
                        if st is None: state[(k, side)] = [t, far]
                        else: st[1] = far
                    elif mv[x] == side and st is not None:
                        D = hi-lo; R = st[1]
                        lo_ = [r for r in R if r < D]; hi_ = [r for r in R if r > D]
                        Ri = lo_[-1] if lo_ else 0; Rj = hi_[0] if hi_ else None
                        out.append((D, Ri, Rj, t-st[0])); del state[(k, side)]
        E ^= fl
        B = sorted(e for e in E | {x+1 for x in E} if (e in E) != ((e-1) in E)); Bs = set(B); new = {}
        for x in A:
            if x+mv[x] in Bs and x+mv[x] not in new: new[x+mv[x]] = ids[x]
        for y in B:
            if y not in new: new[y] = nid; nid += 1
        ids = new; A = B; t += 1
    return t, out
def report(m, b, gaps, show=True):
    Ts = []
    for l in range(1, len(gaps)+1):
        T, out = run(gen(m, b, gaps[:l]), l == len(gaps)); Ts.append(T)
    ex = [round(math.log(Ts[i+1]/Ts[i])/math.log(m), 3) for i in range(len(Ts)-1)]
    mus = {}
    for D, Ri, Rj, dur in out:
        mu = None if Rj is None else (Rj-Ri-D)/D
        mus[(D, Ri, Rj, dur)] = mu
    if show:
        print('m', m, 'b', b, 'gaps', gaps, 'len', len(gen(m, b, gaps)), 'T', Ts, 'exp', ex)
        for key, mu in sorted(mus.items()): print('   D,Ri,Rj,dur', key, 'mu', None if mu is None else round(mu, 3))
    return Ts, ex, mus
