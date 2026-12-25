# Adversarial schedules: minimum total deficiency (of distinct representatives of new error
# half-edges) among failing schedules. Claim checked: deficiency <= 1 never fails.
import sys, random, itertools, adversary as A, mindt, sdr_lib as L

def runs(I, z):
    syn = A.relbd(I.n, I.ends, I.O, z)
    errh = {(e, b) for e in range(I.m) if z >> e & 1 for b in (0, 1)}
    seen = set(); stack = [(frozenset(), 0)]
    while stack:
        H, k = stack.pop()
        if (H, k) in seen: continue
        seen.add((H, k))
        f, odd = I.odd_clusters(H, syn)
        if not odd: yield H, k; continue
        for r in range(1, len(odd) + 1):
            for c in itertools.combinations(odd, r):
                dk = L.deficiency([sorted((I.grow(H, f, {x}) - H) & errh) for x in c])
                if k + dk <= 2: stack.append((I.grow(H, f, set(c)), k + dk))

seed, N = int(sys.argv[1]), int(sys.argv[2]); rng = random.Random(seed); hist = {}; ex = None
fams = [A.Inst(L_, [(i, (i + 1) % L_) for i in range(L_)], [], []) for L_ in (5, 7)]
for it in range(N):
    n = rng.randint(4, 9); m = n + rng.randint(0, 3)
    ends = []
    for _ in range(m):
        a = rng.randrange(n); b = rng.randrange(n)
        while b == a: b = rng.randrange(n)
        ends.append((a, b))
    O = rng.sample(range(n), rng.randint(0, 2))
    Zb = A.relcycles(n, ends, O)
    if not Zb: continue
    Z = A.all_in(Zb)
    for s in (1, 2):
        I = A.Inst.__new__(A.Inst); I.n, I.ends, I.O, I.m = n, ends, set(O), m
        I.S = A.span([w for w in Z if w and bin(w).count('1') <= 2 * s])
        if len(I.S) == len(Zb): continue
        for P in itertools.combinations(range(m), s):
            z = sum(1 << e for e in P); mk = None
            for H, k in runs(I, z):
                if (mk is None or k < mk) and mindt.fails(I, z, H): mk = k
            if mk is not None:
                hist[mk] = hist.get(mk, 0) + 1
                if mk <= 1 and ex is None: ex = dict(n=n, ends=ends, O=O, P=P, k=mk)
print('seed', seed, 'min deficiency over failing schedules:', dict(sorted(hist.items())), 'counterexample to the claim:', ex)
