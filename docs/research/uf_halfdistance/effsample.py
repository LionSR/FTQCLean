# Random errors of weight s = (L - 1)/2 - k on rings of length L (S = 0, d = L), weighted growth
# (key, tie 'all'): look for failures below the half distance.
import sys, random, adversary as A, rules
key, k, seed, N = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
rng = random.Random(seed)
for L in range(21, 32, 2):
    I = A.Inst(L, [(i, (i + 1) % L) for i in range(L)], [], [])
    s = (L - 1) // 2 - k; fails = 0
    for _ in range(N):
        P = rng.sample(range(L), s); z = sum(1 << e for e in P)
        if rules.failing(I, z, (), key, 'all') is not None:
            fails += 1
            if fails == 1: print(key, 'L', L, 's', s, 'FAIL', sorted(P), flush=True)
    # also: at the half distance itself, how common are failures
    s0 = (L - 1) // 2; f0 = 0
    for _ in range(N):
        P = rng.sample(range(L), s0); z = sum(1 << e for e in P)
        f0 += rules.failing(I, z, (), key, 'all') is not None
    print(key, 'L', L, f'failures at s = half-{k}:', fails, '/', N, ' at s = half:', f0, '/', N, flush=True)
