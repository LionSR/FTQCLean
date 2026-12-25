# Weighted growth (DN Sec. 5 key: number of boundary vertices, 'bverts'), tie 'all', WITH erasures:
# t erased edges (error arbitrary on them) and s errors outside, sharp S = span of relative cycles
# of weight <= t + 2s (so d > t + 2s). Records total deficiency and checks for real failures.
import sys, os, random, adversary as A, rules, sdr_lib as L, compdef

def total_def(I, z, eps, key):
    errh = {(e, b) for e in range(I.m) if z >> e & 1 and e not in eps for b in (0, 1)}
    syn = A.relbd(I.n, I.ends, I.O, z); H = frozenset((e, b) for e in eps for b in (0, 1)); tot = 0
    while True:
        f, odd = I.odd_clusters(H, syn)
        if not odd: return tot
        k = {r: rules.keyfun(I, H, f, r, key) for r in odd}; mn = min(k.values())
        ch = [r for r in odd if k[r] == mn]
        tot += L.deficiency([sorted((I.grow(H, f, {r}) - H) & errh) for r in ch])
        H = I.grow(H, f, set(ch))

key, seed, N = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
nmin, nmax, extra = (int(os.environ.get(x, y)) for x, y in (("NMIN", 5), ("NMAX", 14), ("EXTRA", 3)))
rng = random.Random(seed); hist = {}; runs = 0
for it in range(N):
    n = rng.randint(nmin, nmax); m = n + rng.randint(0, extra)
    ends = []
    for _ in range(m):
        a = rng.randrange(n); b = rng.randrange(n)
        while b == a: b = rng.randrange(n)
        ends.append((a, b))
    O = rng.sample(range(n), rng.randint(0, 2))
    Zb = A.relcycles(n, ends, O)
    if not Zb or len(Zb) > 12: continue
    Z = A.all_in(Zb)
    I = A.Inst.__new__(A.Inst); I.n, I.ends, I.O, I.m = n, ends, set(O), m
    for _ in range(6):
        t = rng.randint(0, int(os.environ.get("TMAX", 4))); s = rng.randint(0, int(os.environ.get("SMAX", 3)))
        if t + s == 0 or t + s > m: continue
        I.S = A.span([w for w in Z if w and bin(w).count('1') <= t + 2 * s])
        if len(I.S) == len(Zb): continue
        edges = rng.sample(range(m), t + s); eps = tuple(edges[:t]); P = edges[t:]
        z = sum(1 << e for e in P) + sum(1 << e for e in eps if rng.random() < 0.5)
        runs += 1
        d = compdef.comp_deficiency(I, z, eps, key)[0]; hist[d] = hist.get(d, 0) + 1
        if d >= 2: print("per-cluster deficiency 2:", dict(n=n, ends=ends, O=O, eps=eps, P=P, z=z), flush=True)
        if rules.failing(I, z, eps, key, 'all') is not None:
            print('FAIL', key, dict(n=n, ends=ends, O=O, eps=eps, P=P, z=z, t=t, s=s, deficiency=d), flush=True)
            sys.exit()
    if it % 20000 == 0: print(key, 'seed', seed, 'it', it, 'runs', runs, 'deficiency', dict(sorted(hist.items())), 'no failure so far', flush=True)
print(key, 'seed', seed, 'runs', runs, 'deficiency', dict(sorted(hist.items())), 'no failure', flush=True)
