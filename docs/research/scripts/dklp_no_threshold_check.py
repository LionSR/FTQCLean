"""Checks for docs/research/surface-memory/dklp_no_threshold.md. Exact or random checks of the steps; not a proof.
(a) the table of the rule in the plane, from the 4D rule, and that other faces never flip;
(b) domination of the heat bath by the noisy rule;  (c) the constants J, R of the theorem;
(d) the parity of a 4D cycle over a position;
(f) the full chain in a small box: P(face = 0) from the full box is at most its value under pi."""
import itertools, math, random
import numpy as np
rnd = random.Random(1)
L, D = 4, 4
def shift(v, i, s=1): return v[:i] + ((v[i] + s) % L,) + v[i+1:]
def edges(f):
    v, i, j = f
    return [(v, i), (v, j), (shift(v, j), i), (shift(v, i), j)]
V = list(itertools.product(range(L), repeat=D))
F = [(v, i, j) for v in V for i in range(D) for j in range(i+1, D)]
def bd(E):
    m = {}
    for f in E:
        for e in edges(f): m[e] = m.get(e, 0) ^ 1
    return {e for e, x in m.items() if x}
def cube(v, i, j, k):
    return [(v, i, j), (shift(v, k), i, j), (v, i, k), (shift(v, j), i, k), (v, j, k), (shift(v, i), j, k)]
plane = [((x, y, 0, 0), 0, 1) for x in range(L) for y in range(L)]
P = set(plane)
# (a)
for _ in range(100):
    E = {f for f in plane if rnd.random() < rnd.choice((.2, .5, .8))}; S = bd(E)
    for f in F:
        k = sum(e in S for e in edges(f))
        if f not in P: assert k <= 1
        else:
            (x, y, _, _) = f[0]
            n = sum((((x+a) % L, (y+b) % L, 0, 0), 0, 1) in E for a, b in ((1,0),(-1,0),(0,1),(0,-1)))
            assert k == (4 - n if f in E else n)
print('a ok')
# (b), (c)
worst = 0
for p in np.linspace(.001, .999, 400):
    for d in (1e-4, .01, .1, .25, 1):
        h = math.atanh(p); J = .5 * math.log(4/(d*p)); R = math.ceil(4/(p*d) * math.log(4/(p*d)))
        r = [1/(1+math.exp(-(2*h + 4*J*(n-2)))) for n in range(5)]
        assert all(a <= b + 1e-12 for a, b in zip(r, (p, p, (1+p)/2, 1, 1)))
        z = 4*J/(h*R) + (1 + 1/R) * math.exp(-2*J)/h
        worst = max(worst, z/d)
print('b, c ok; largest (bound / delta) =', round(worst, 4)); assert worst <= 1
# (d)
cubes = [(v,)+c for v in V for c in itertools.combinations(range(D), 3)]
def par(C):
    c = {}
    for (v, i, j) in C:
        if (i, j) == (0, 1): c[v[:2]] = c.get(v[:2], 0) ^ 1
    return {c.get((x, y), 0) for x in range(L) for y in range(L)}
for t in range(200):
    C = set()
    for c in rnd.sample(cubes, rnd.randrange(1, 200)): C ^= set(cube(*c))
    assert not bd(C) and par(C) == {0}
    for (i, j) in itertools.combinations(range(D), 2):
        if rnd.random() < .5:
            Q = set()
            for a in range(L):
                for bb in range(L):
                    v = [0]*D; v[i] = a; v[j] = bb; Q.add((tuple(v), i, j))
            C ^= Q
            if (i, j) == (0, 1): inP = True
        elif (i, j) == (0, 1): inP = False
    assert not bd(C) and par(C) == {int(inP)}
print('d ok')
# (f)
R = 3; N = 1 << (R*R); idx = np.arange(N)
b = np.array([(idx >> k) & 1 for k in range(R*R)]).reshape(R, R, N)
g = np.zeros((R+2, R+2, N), int); g[1:-1, 1:-1] = b
Dn = (g[1:,1:-1] != g[:-1,1:-1]).sum((0,1)) + (g[1:-1,1:] != g[1:-1,:-1]).sum((0,1))
for p in (.1, .4, .8):
    h = math.atanh(p)
    for J in (math.log(1+1/p)/4, 1.5):
        J = max(J, math.log(1+1/p)/4)
        w = np.exp(h*(2*b.sum((0,1)) - R*R) - 2*J*Dn); pi = w/w.sum()
        q = np.zeros(N); q[-1] = 1          # noisy rule in the box, zeros outside, from the full box
        for t in range(60):
            for c in (0, 1):
                for i in range(R):
                    for j in range(R):
                        if (i+j) % 2 == c:
                            n = g[i,j+1] + g[i+2,j+1] + g[i+1,j] + g[i+1,j+2]
                            a = np.array([p, p, (1+p)/2, 1, 1])[n]; k = i*R+j; s = q + q[idx ^ (1 << k)]
                            q = np.where(b[i,j] == 1, a*s, (1-a)*s)
            assert all(q[b[i,j] == 0].sum() <= pi[b[i,j] == 0].sum() + 1e-12 for i in range(R) for j in range(R))
print('f ok')
