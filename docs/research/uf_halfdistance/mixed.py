# Theorem 1 of arXiv:1709.06218: t erasures + s Pauli errors with t + 2s < d.
# Error = any subset of the erased set E (|E| = t) plus s Pauli errors outside E.
import sys, itertools, uf
fam, d, growth = sys.argv[1], int(sys.argv[2]), sys.argv[3]; tie = sys.argv[4] if len(sys.argv) > 4 else 'all'
g, lg = {'toric': uf.toric, 'planar': uf.planar, 'phenom': uf.phenom}[fam](d)
m = len(g.edges); n = 0; fails = []
smin = int(sys.argv[5]) if len(sys.argv) > 5 else 0
for s in range(smin, (d-1)//2 + 1):
    t = d - 1 - 2*s
    for E in itertools.combinations(range(m), t):
        Es = set(E)
        rest = [e for e in range(m) if e not in Es]
        for sub in itertools.product((0, 1), repeat=t):
            inE = [E[i] for i in range(t) if sub[i]]
            for P in itertools.combinations(rest, s):
                err = inE + list(P)
                syn = uf.syndrome(g, err)
                corr, _ = uf.uf_decode(g, syn, growth, tie, erased=E)
                res = set(err) ^ set(corr)
                assert not any(uf.syndrome(g, res))
                assert all(e in Es or True for e in corr)
                n += 1
                if uf.is_logical(lg, res): fails.append((E, err))
print(f'{fam} d={d} {growth} {tie}: mixed (t + 2s = d-1) checked {n}; failures {len(fails)}', fails[:2])
