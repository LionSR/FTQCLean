# toric d=9, all errors of weight <= 4, up to translation: the error contains edge 0 or 1
# (the horizontal / vertical edge at the origin) and, when it contains only edge 1 there,
# not edge 0. Every error is a translate of one of these.
import sys, itertools, uf
d = 9; growth = sys.argv[1]; tie = sys.argv[2] if len(sys.argv) > 2 else 'all'
g, lg = uf.toric(d); m = len(g.edges)
assert g.edges[0] in ((0, 1), (1, 0)) and set(g.edges[1]) == {0, d}, g.edges[:2]
n = 0; fails = []
for first, others in ((0, range(1, m)), (1, range(2, m))):
    for w in range(0, 4):
        for rest in itertools.combinations(others, w):
            err = (first,) + rest
            corr, _ = uf.uf_decode(g, uf.syndrome(g, err), growth, tie)
            res = set(err) ^ set(corr)
            assert not any(uf.syndrome(g, res))
            n += 1
            if uf.is_logical(lg, res): fails.append(err)
print(f'toric d=9 {growth} {tie}: checked {n} errors (weight <= 4, up to translation); failures {len(fails)}', fails[:3])
