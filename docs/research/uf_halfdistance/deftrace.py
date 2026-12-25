# Trace a run of weighted growth (key bverts, tie 'all') with a deficient round.
import sys, random, adversary as A, rules, sdr_lib as L
rng = random.Random(int(sys.argv[1])); shown = 0
while shown < int(sys.argv[2]):
    n = rng.randint(4, 9); m = n + rng.randint(0, 3)
    ends = []
    for _ in range(m):
        a = rng.randrange(n); b = rng.randrange(n)
        while b == a: b = rng.randrange(n)
        ends.append((a, b))
    O = rng.sample(range(n), rng.randint(0, 1))
    I = A.Inst.__new__(A.Inst); I.n, I.ends, I.O, I.m = n, ends, set(O), m
    t = rng.randint(0, 2); s = rng.randint(1, 3)
    edges = rng.sample(range(m), min(m, t + s)); eps = tuple(edges[:t]); P = edges[t:]
    z = sum(1 << e for e in P)
    errh = {(e, b) for e in P for b in (0, 1)}
    syn = A.relbd(n, ends, O, z); H = frozenset((e, b) for e in eps for b in (0, 1)); log = []; tot = 0
    while True:
        f, odd = I.odd_clusters(H, syn)
        if not odd: break
        k = {r: rules.keyfun(I, H, f, r, 'bverts') for r in odd}; mn = min(k.values())
        ch = [r for r in odd if k[r] == mn]
        news = [sorted((I.grow(H, f, {r}) - H) & errh) for r in ch]
        dk = L.deficiency(news); tot += dk
        vs = lambda r: [v for v in range(n) if f(v) == r]
        log.append((dict((tuple(vs(r)), k[r]) for r in odd), [vs(r) for r in ch], news, dk))
        H = I.grow(H, f, set(ch))
    if tot >= 1:
        shown += 1
        print('graph', dict(n=n, ends=ends, O=O, eps=eps, P=P))
        for (keys, ch, news, dk) in log:
            print('  odd clusters (key)', keys, 'grow', ch, 'new error halves', news, 'deficiency', dk)
