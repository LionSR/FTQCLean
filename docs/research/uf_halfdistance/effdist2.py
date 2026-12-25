# Effective distance of weighted growth (key, tie 'all') on rings of length L (S = 0, d = L), t = 0:
# the smallest s such that some error of weight s is not corrected. Exhaustive, up to rotation
# (the error contains edge 0).
import sys, itertools, adversary as A, rules
key = sys.argv[1]
for L in range(int(sys.argv[2]), int(sys.argv[3]) + 1, int(sys.argv[4]) if len(sys.argv) > 4 else 2):
    I = A.Inst(L, [(i, (i + 1) % L) for i in range(L)], [], [])
    smin = None
    for s in range(1, (L - 1) // 2 + 1):
        for rest in itertools.combinations(range(1, L), s - 1):
            z = 1 | sum(1 << e for e in rest)
            if rules.failing(I, z, (), key, 'all') is not None:
                smin = (s, (0,) + rest); break
        if smin: break
    print(key, 'L = d =', L, 'smallest failing s:', smin, '(half distance', (L - 1) // 2, ')', flush=True)
