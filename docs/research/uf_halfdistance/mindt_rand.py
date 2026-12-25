# Random graphs, sharp S (span of relative cycles of weight <= 2s): minimum number of double
# takes among failing adversarial schedules (capped at 3).
import sys, random, itertools, adversary as A, mindt
seed, N = int(sys.argv[1]), int(sys.argv[2]); rng = random.Random(seed)
hist = {}; ex1 = None
for it in range(N):
    n = rng.randint(4, 8); m = rng.randint(n, n + n // 2 + 2)
    ends = []
    for _ in range(m):
        a = rng.randrange(n); b = rng.randrange(n)
        while b == a: b = rng.randrange(n)
        ends.append((a, b))
    O = rng.sample(range(n), rng.randint(0, 2))
    Zb = A.relcycles(n, ends, O)
    if not Zb or len(Zb) > 8: continue
    Z = A.all_in(Zb)
    for s in (1, 2):
        I = A.Inst.__new__(A.Inst); I.n, I.ends, I.O, I.m = n, ends, set(O), m
        I.S = A.span([w for w in Z if w and bin(w).count('1') <= 2 * s])
        if len(I.S) == len(Zb): continue
        for _ in range(4):
            P = rng.sample(range(m), s); z = sum(1 << e for e in P)
            syn = A.relbd(n, ends, O, z); mk = None
            for H, k, vs in mindt.runs(I, syn):
                if (mk is None or k < mk) and mindt.fails(I, z, H): mk = k
            if mk is not None:
                hist[mk] = hist.get(mk, 0) + 1
                if mk <= 1 and ex1 is None: ex1 = dict(n=n, ends=ends, O=O, s=s, P=P, k=mk)
print('min double takes over failing schedules:', dict(sorted(hist.items())), 'example with <= 1:', ex1)
