# Rings of length L (S = 0, d = L) with pendant edges and erased ring segments, so that clusters
# have different numbers of boundary vertices. Weighted growth, tie 'all', key from argv.
# All errors with t + 2s < L on the ring edges (and pendants), erasure = chosen ring edges.
import sys, random, itertools, adversary as A, rules
key, seed, N = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed); cases = 0
for it in range(N):
    L = rng.choice([5, 7, 9, 11]); ends = [(i, (i + 1) % L) for i in range(L)]; n = L
    for _ in range(rng.randint(0, 4)):
        a = rng.randrange(L); ends.append((a, n)); n += 1
    I = A.Inst(n, ends, [], [])
    t = rng.randint(1, L - 2)
    eps = tuple(sorted(rng.sample(range(L), t)))
    smax = (L - 1 - t) // 2
    for s in range(0, smax + 1):
        rest = [e for e in range(I.m) if e not in eps]
        Ps = list(itertools.combinations(rest, s))
        rng.shuffle(Ps)
        for P in Ps[:30]:
            for sub in range(1 << t):
                z = sum(1 << e for e in P) + sum(1 << eps[i] for i in range(t) if sub >> i & 1)
                if z == 0: continue
                cases += 1
                if rules.failing(I, z, eps, key, 'all') is not None:
                    print('FAIL', key, dict(L=L, n=n, ends=ends, eps=eps, P=P, z=z, t=t, s=s), flush=True)
                    sys.exit()
print(key, 'seed', seed, 'cases', cases, 'no failure', flush=True)
