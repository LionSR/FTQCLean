# Weighted growth, tie 'all': find runs whose total deficiency of distinct representatives is >= 2
# on sparse graphs (long cycles), and test them for a real failure with the sharp S.
import sys, random, adversary as A, rules, sdr_lib as L
key, seed, N = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed); hist = {}; tested = 0
for it in range(N):
    import os; n = rng.randint(int(os.environ.get("NMIN", 5)), int(os.environ.get("NMAX", 14))); m = n + rng.randint(0, int(os.environ.get("EXTRA", 3)))
    ends = []
    for _ in range(m):
        a = rng.randrange(n); b = rng.randrange(n)
        while b == a: b = rng.randrange(n)
        ends.append((a, b))
    O = rng.sample(range(n), rng.randint(0, 2))
    Zb = A.relcycles(n, ends, O)
    if not Zb: continue
    Z = A.all_in(Zb)
    I = A.Inst.__new__(A.Inst); I.n, I.ends, I.O, I.m = n, ends, set(O), m
    for s in (2, 3, 4):
        I.S = A.span([w for w in Z if w and bin(w).count('1') <= 2 * s])
        if len(I.S) == len(Zb): continue
        for _ in range(6):
            P = rng.sample(range(m), s); z = sum(1 << e for e in P)
            tot = L.total_deficiency(I, z, key)
            hist[tot] = hist.get(tot, 0) + 1
            if tot >= 2:
                tested += 1
                if rules.failing(I, z, (), key, 'all') is not None:
                    print('FAIL', key, dict(n=n, ends=ends, O=O, P=P, tot=tot)); sys.exit()
print(key, 'seed', seed, 'deficiency histogram', dict(sorted(hist.items())), 'tested >= 2:', tested, 'no failure')
