import sys, random, itertools, adversary as A, rules
key, tie, seed, N = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
rng = random.Random(seed); ninst = ncase = 0
for it in range(N):
    I = A.random_inst(rng)
    if I.d is None or I.d < 3: continue
    ninst += 1
    for s in range(1, (I.d - 1) // 2 + 1):
        for P in itertools.combinations(range(I.m), s):
            z = sum(1 << e for e in P); ncase += 1
            if rules.failing(I, z, (), key, tie) is not None:
                print('FAIL', key, tie, dict(n=I.n, ends=I.ends, O=sorted(I.O), S=I.S, d=I.d, z=z)); sys.exit()
print(key, tie, 'seed', seed, 'instances', ninst, 'cases', ncase, 'no failure')
