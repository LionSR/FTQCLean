import sys, numpy as np
# Lake 2D decoder at v=inf (LakeTwoD.Move): links (x,y,a), a=0 horizontal (x,y)-(x+1,y), a=1 vertical.
def anyons(E):
    cnt = {}
    for (x,y,a) in E:
        for s in ((x,y), (x+1,y) if a==0 else (x,y+1)):
            cnt[s] = cnt.get(s,0) ^ 1
    return [s for s,c in cnt.items() if c]
def rank(sg, a): return -sg*(a+1)
def decide(A, r):
    best = None  # (dist, rank, sg, a)
    cones = {}
    for z in A:
        if z == r: continue
        for a in (0,1):
            for sg in (1,-1):
                d = sg*(z[a]-r[a]); lat = abs(z[1-a]-r[1-a])
                if d >= 1 and lat <= d:
                    k = (sg,a)
                    if k not in cones or d < cones[k]: cones[k] = d
    if not cones: return None
    sg, a = min(cones, key=lambda k: (cones[k], rank(*k)))
    d = cones[(sg,a)]
    if (-sg,a) in cones and cones[(-sg,a)] <= d: return None
    return (sg, a)
def step(E):
    A = anyons(E); As = set(A); fl = set()
    for r in A:
        m = decide(As, r)
        if m is None: continue
        sg, a = m
        if sg == 1: fl.add((r[0], r[1], a))
        else: fl.add((r[0]-(a==0), r[1]-(a==1), a))
    return E ^ fl
rng = np.random.default_rng(int(sys.argv[1]))
worst_t = 0; worst_spread = 0; stuck = 0
for trial in range(int(sys.argv[2])):
    w = int(rng.integers(2, 9)); p = float(rng.uniform(0.15, 0.6))
    E = set()
    for x in range(w):
        for y in range(w):
            for a in (0,1):
                if rng.random() < p: E.add((x,y,a))
    t = 0; spread = 0
    while anyons(E):
        E = step(E); t += 1
        for (x,y,a) in E:
            spread = max(spread, -x, -y, x-w, y-w)
        if t > 20*w + 50: stuck += 1; break
    worst_t = max(worst_t, t/w); worst_spread = max(worst_spread, spread/w)
print('max time/w', round(worst_t,2), 'max spread/w', round(worst_spread,2), 'stuck', stuck)
