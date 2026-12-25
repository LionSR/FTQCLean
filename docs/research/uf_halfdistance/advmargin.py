# Adversarial subset growth on rings of length L (S = 0, d = L), t = 0: the smallest s that fails.
import sys, itertools, adversary as A
for L in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    I = A.Inst(L, [(i, (i + 1) % L) for i in range(L)], [], [])
    f = None
    for s in range(1, (L - 1) // 2 + 1):
        for rest in itertools.combinations(range(1, L), s - 1):
            z = 1 | sum(1 << e for e in rest)
            if I.failing(z, (), 'adv') is not None: f = (s, (0,) + rest); break
        if f: break
    print('ring', L, 'adversarial: smallest failing s', f, ' 2s =', 2 * f[0] if f else None, ' d - 1 - 2s =', L - 1 - 2 * f[0] if f else None, flush=True)
