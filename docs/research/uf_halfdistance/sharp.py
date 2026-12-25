# Sharpest test: for errors of weight s, S_s = span of all relative cycles of weight <= 2s,
# so d > 2s holds with the largest possible S (the hardest case to fail is the easiest here).
# Rule: key/tie of rules.py, or 'adv' / 'adv1' / 'uniform'.
import sys, random, itertools, adversary as A, rules
key, tie, seed, N, nmax = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
rng = random.Random(seed); ni = nc = 0
for it in range(N):
    n = rng.randint(4, nmax); m = rng.randint(n, n + n // 2 + 3)
    ends = []
    for _ in range(m):
        a = rng.randrange(n); b = rng.randrange(n)
        while b == a: b = rng.randrange(n)
        ends.append((a, b))
    O = rng.sample(range(n), rng.randint(0, 2))
    Zb = A.relcycles(n, ends, O)
    if not Zb or len(Zb) > 13: continue
    Z = A.all_in(Zb); ni += 1
    if ni % 2000 == 0: print(key, tie, "seed", seed, "instances", ni, "cases", nc, "no failure so far", flush=True)
    for s in (2, 3, 4):
        Ss = [w for w in Z if w and bin(w).count('1') <= 2 * s]
        I = A.Inst.__new__(A.Inst); I.n, I.ends, I.O, I.m = n, ends, set(O), m
        I.S = A.span(Ss)
        if len(I.S) == len(Zb): continue          # no logical left
        for _ in range(15):
            P = rng.sample(range(m), s); z = sum(1 << e for e in P); nc += 1
            bad = I.failing(z, (), key) if key in ('adv', 'adv1', 'uniform') else rules.failing(I, z, (), key, tie)
            if bad is not None:
                print('FAIL', key, tie, dict(n=n, ends=ends, O=sorted(O), s=s, P=P)); sys.exit()
print(key, tie, 'seed', seed, 'instances', ni, 'cases', nc, 'no failure')
