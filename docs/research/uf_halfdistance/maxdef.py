# Hill-climb error sets (and erasures) to maximise the deficiency within one final cluster under
# weighted growth (key, tie 'all'), on a toric grid, a ring, and random sparse graphs.
import sys, random, adversary as A, compdef, uf
key, seed = sys.argv[1], int(sys.argv[2]); rng = random.Random(seed)
def fam(name):
    if name.startswith('toric'):
        g, _ = uf.toric(int(name[5:])); I = A.Inst.__new__(A.Inst)
        I.n, I.ends, I.O, I.m = g.nv, list(g.edges), set(), len(g.edges); return I
    if name.startswith('ring'):
        L = int(name[4:]); I = A.Inst.__new__(A.Inst)
        I.n, I.ends, I.O, I.m = L, [(i, (i + 1) % L) for i in range(L)], set(), L; return I
    n = 30; ends = [(i, (i + 1) % n) for i in range(n)] + [(rng.randrange(n), rng.randrange(n)) for _ in range(8)]
    ends = [(a, b) for a, b in ends if a != b]
    I = A.Inst.__new__(A.Inst); I.n, I.ends, I.O, I.m = n, ends, set(), len(ends); return I
for name in ('toric6', 'toric8', 'ring40', 'rand', 'rand'):
    I = fam(name); best = 0
    for restart in range(6):
        s = rng.randint(4, 12); t = rng.randint(0, 4)
        P = set(rng.sample(range(I.m), s)); eps = set(rng.sample([e for e in range(I.m) if e not in P], t))
        val = compdef.comp_deficiency(I, sum(1 << e for e in P), tuple(sorted(eps)), key)[0]
        for step in range(300):
            P2, E2 = set(P), set(eps)
            if rng.random() < 0.7 or not E2:
                o = rng.choice(sorted(P2)); P2.remove(o); P2.add(rng.choice([e for e in range(I.m) if e not in P2 and e not in E2]))
            else:
                o = rng.choice(sorted(E2)); E2.remove(o); E2.add(rng.choice([e for e in range(I.m) if e not in P2 and e not in E2]))
            v = compdef.comp_deficiency(I, sum(1 << e for e in P2), tuple(sorted(E2)), key)[0]
            if v >= val: P, eps, val = P2, E2, v
        best = max(best, val)
    print(key, name, 'max deficiency in one final cluster found:', best, flush=True)
