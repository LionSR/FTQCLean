# Rings of length L (S = 0, so d = L) with random pendant trees (they create no cycle, so d = L);
# weighted growth rules of rules.py, all errors of weight s with 2s < d on the ring and pendants.
import sys, random, itertools, adversary as A, rules
key, tie, seed, N = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
rng = random.Random(seed); nc = 0
for it in range(N):
    L = rng.choice([5, 5, 7]); ends = [(i, (i + 1) % L) for i in range(L)]; n = L
    for _ in range(rng.randint(1, 7)):
        a = rng.randrange(n); ends.append((a, n)); n += 1
    I = A.Inst(n, ends, [], [])
    assert I.d == L
    for s in range(1, (L - 1) // 2 + 1):
        for P in itertools.combinations(range(I.m), s):
            z = sum(1 << e for e in P); nc += 1
            if rules.failing(I, z, (), key, tie) is not None:
                print('FAIL', key, tie, dict(n=n, ends=ends, d=L, z=z, edges=P)); sys.exit()
print(key, tie, 'ring+pendants seed', seed, 'cases', nc, 'no failure')
