# Exhaustive search on rings of length L (S = 0, d = L): erasures eps of size t and errors of size s
# outside eps (zero on eps), t + 2s < L, for failures of weighted growth (key, tie 'all').
import sys, itertools, adversary as A, rules
key = sys.argv[1]; tmax = int(sys.argv[2])
for L in range(5, int(sys.argv[3]) + 1):
    I = A.Inst(L, [(i, (i + 1) % L) for i in range(L)], [], [])
    found = None; cases = 0
    for t in range(0, tmax + 1):
        for eps in itertools.combinations(range(L), t):
            if eps and eps[0] != 0 and t > 0: continue          # rotation symmetry
            rest = [e for e in range(L) if e not in eps]
            for s in range(0 if t else 1, (L - 2 - t) // 2 + 1):
                for P in itertools.combinations(rest, s):
                    z = sum(1 << e for e in P); cases += 1
                    if rules.failing(I, z, eps, key, 'all') is not None:
                        found = (t, eps, s, P); break
                if found: break
            if found: break
        if found: break
    print(key, 'L =', L, 'cases', cases, 'first failure (t, eps, s, P):', found, flush=True)
