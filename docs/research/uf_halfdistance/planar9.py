# Planar d = 9, random errors of weight 4 (t = 0), weighted growth (key, tie 'all').
import sys, random, uf
key, N = sys.argv[1], int(sys.argv[2]); rng = random.Random(1)
g, lg = uf.planar(9); m = len(g.edges); f = 0
for _ in range(N):
    err = rng.sample(range(m), 4)
    corr, _ = uf.uf_decode(g, uf.syndrome(g, err), key, 'all')
    res = set(err) ^ set(corr); assert not any(uf.syndrome(g, res))
    f += uf.is_logical(lg, res)
print('planar d=9', key, 'tie all: random errors of weight 4:', N, 'failures', f, flush=True)
