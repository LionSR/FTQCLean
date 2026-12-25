"""Checks for the crowded-walk lemma of dklp_measurement_free_next.md, Section "The lemma in full".

(a) The geometry of the causes, by enumeration on (Z/L)^4: for every kind of circuit location, all
    noise points (n, w) of both sectors that it can cause. Checks the space distance (at most 4),
    the time offset e = 2 n - h (from 1 to 4), and the number of noise points (at most 2464).
(b) The inequality of the abstract lemma on random and on hierarchical sets of indices.
"""
import itertools, random
L = 9
DIRS = range(4)
SUBS = [frozenset(s) for r in range(5) for s in itertools.combinations(DIRS, r)]
def e(i): return tuple(int(i == j) for j in DIRS)
def add(u, v, k=1): return tuple((a + k * b) % L for a, b in zip(u, v))
def shift(I): return tuple(int(j in I) for j in DIRS)
def circ(x): return min(x % L, -x % L)
def dist(u, v): return max(circ(a - b) for a, b in zip(u, v))
def neg(u): return tuple(-a % L for a in u)
FULL = frozenset(DIRS)
def dual(c): return (neg(c[0]), FULL - c[1])

def supp_all(m, c):
    """Union over all possible gates of the layer: a superset of the qubits of the location."""
    v, S = c
    out = {c}
    if 1 <= m <= 6 and len(S) == 1:
        (i,) = S
        for j in DIRS:
            if j != i:
                for s in (0, 1): out.add((add(v, e(j), -s), S | {j}))
    if m >= 8 and len(S) == 2:
        for i in S: out.add((v, frozenset({i})))
    return out
def edg(q): return {(add(q[0], e(j), s), frozenset({i})) for i in q[1] for j in q[1] - {i} for s in (0, 1)}
def cof(q): return {(add(q[0], e(j), -s), q[1] | {j}) for j in FULL - q[1] for s in (0, 1)}
def nearM(m, q):
    if len(q[1]) == 2 and m <= 6: return edg(q)
    return {q} if len(q[1]) == 1 and m <= 7 else set()
def nearW(m, q):
    if len(q[1]) == 2: return {q}
    return {(q[0], q[1] | {j}) for j in FULL - q[1]} if len(q[1]) == 1 and m >= 8 else set()
def nearU(m, q):
    if len(q[1]) == 2: return {q}
    return cof(q) if len(q[1]) == 1 and m <= 6 else set()
SHIFTS = {}
for S in SUBS:
    if len(S) in (1, 2):
        SHIFTS[S] = {tuple(a + b for a, b in zip(shift(I), shift(J)))
                     for I in SUBS if len(I) <= 2 for J in SUBS if J <= S}

def check_causes():
    maxd = maxn = 0; offs = set()
    v = (0, 0, 0, 0)
    for m in range(11):
        for S in SUBS:
            for s in (0, 1):
                for par in (0, 1):            # parity of the half round h
                    h = 100 + par
                    pts = set()
                    for q in supp_all(m, (v, S)):
                        zs = set()
                        if h % 2 == s:
                            zs |= {((h - s) // 2, d) for d in nearM(m, q)}
                            zs |= {((h + 2 - s) // 2, d) for d in nearW(m, q)}
                        else:
                            zs |= {((h + 1 - s) // 2, dual(d)) for d in nearU(m, q)}
                        for t, (u, R) in zs:
                            for sft in SHIFTS[R]: pts.add((t + 1, add(u, sft)))
                    true = v if par == 0 else neg(v)
                    for n, w in pts:
                        maxd = max(maxd, dist(true, w if s == 0 else neg(w)))
                        offs.add(2 * n - h)
                    maxn = max(maxn, len(pts))
    print("space distance <=", maxd, " offsets 2n-h:", sorted(offs), " noise points per location <=", maxn)
    assert maxd <= 4 and min(offs) >= 1 and max(offs) <= 4 and maxn <= 2464

def clusters(pts, G):
    """Merge while two sets are at distance <= G min^2. pts are integers, distance 2|x-y|."""
    cl = [[p] for p in sorted(pts)]
    done = False
    while not done:
        done = True
        for a, b in itertools.combinations(range(len(cl)), 2):
            d = min(2 * abs(x - y) for x in cl[a] for y in cl[b])
            if d <= G * min(len(cl[a]), len(cl[b])) ** 2:
                cl[a] += cl.pop(b); done = False; break
    return cl
def hier(m, gaps):
    """Pairs of pairs of ... with growing gaps, repeated along the walk."""
    block = [0]
    for g in gaps: block = block + [x + block[-1] + g for x in block]
    out, x = [], 0
    while x < m:
        out += [x + y for y in block if x + y < m]; x += block[-1] + gaps[-1] * 4 + 1
    return out
def check_lemma(G, runs=150):
    """#J <= 4 M + 16 m / G for the largest cluster M (here beta' = 1, delta = 2 |x - y|)."""
    worst = 0
    for _ in range(runs):
        m = random.randint(50, 1500)
        if random.random() < .3:
            J = random.sample(range(m), random.randint(1, m // 8))
        else:                             # near the critical gaps, G 4^i / 2 up to a factor
            f = random.uniform(.5, 1.5)
            J = hier(m, [int(f * G * 4 ** i / 2) + 1 for i in range(random.randint(1, 4))])
        M = max(map(len, clusters(J, G)))
        worst = max(worst, len(J) / (4 * M + 16 * m / G))
        assert len(J) <= 4 * M + 16 * m / G
    print("lemma: G =", G, " largest ratio of the two sides", round(worst, 3))

if __name__ == "__main__":
    random.seed(1)
    check_causes()
    for G in (16, 32, 64): check_lemma(G)
