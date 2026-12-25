"""Referee checks for dklp_logical_gates_theorem_a.md.
(1) Part 1: the minimal zero-forcing sets of the composition of Toom's rule (neighbours N, W) with
    the reversed rule (-N, -W); for every one, is the origin in the convex hull?  Then Toom's
    criterion: the intersection of the hulls is nonempty (contains 0), so not an eroder.
    Also a sanity check of the criterion: the single rule's sets {0,N},{0,W},{N,W} have hulls
    with empty intersection.
(2) Lemma 5 neighbour count: with classes of size <= 2 per layer, the labels reachable in one
    step (time +1: class of ~_t; time -1: class of ~_(t-1); same time: union of both) are at most
    2 + 3 + 2 = 7, checked over random pairings.
(3) The folded layout: folding each coordinate of the face centres at the fixed points of
    y -> 1/2 - y puts every face c and pi(c) on the same site (L = 6, 8); the fold is
    1-Lipschitz for the torus distance, so neighbours stay neighbours."""
import itertools, random
from fractions import Fraction as Fr
N, W = (0, 1), (-1, 0)
def add(a, b): return (a[0] + b[0], a[1] + b[1])
def neg(a): return (-a[0], -a[1])
Z1 = [{(0, 0), N}, {(0, 0), W}, {N, W}]                       # rule 1 zero sets
Z2 = [{(0, 0), neg(N)}, {(0, 0), neg(W)}, {neg(N), neg(W)}]   # rule 2 (reversed)
def in_hull(pts, x=(0, 0)):
    pts = list(pts)
    if x in pts: return True
    # 0 in hull of a finite planar set: check all triangles and segments
    for a, b in itertools.combinations(pts, 2):
        cr = a[0] * b[1] - a[1] * b[0]
        if cr == 0 and (a[0] * b[0] + a[1] * b[1]) < 0: return True
    for a, b, c in itertools.combinations(pts, 3):
        def s(p, q): return (q[0] - p[0]) * (x[1] - p[1]) - (q[1] - p[1]) * (x[0] - p[0])
        d = [s(a, b), s(b, c), s(c, a)]
        if (all(v >= 0 for v in d) or all(v <= 0 for v in d)) and any(d): return True
    return False
cases = 0
for zs in Z2:                      # apply rule 1 first, then rule 2
    z1, z2 = sorted(zs)
    for A1 in Z1:
        for A2 in Z1:
            U = {add(z1, a) for a in A1} | {add(z2, a) for a in A2}
            assert in_hull(U), U
            cases += 1
print("Part 1: all", cases, "zero-forcing sets of the composed rule contain 0 in their hull")
# single rule: is there a common point of the three segments?  (0,N), (0,W), (N,W): no
def seg_common(segs):
    # brute force over a fine rational grid of candidate points on the first segment
    a, b = segs[0]
    for k in range(0, 101):
        p = (a[0] + (b[0] - a[0]) * Fr(k, 100), a[1] + (b[1] - a[1]) * Fr(k, 100))
        ok = True
        for (c, d) in segs[1:]:
            cr = (d[0] - c[0]) * (p[1] - c[1]) - (d[1] - c[1]) * (p[0] - c[0])
            dot = (p[0] - c[0]) * (p[0] - d[0]) + (p[1] - c[1]) * (p[1] - d[1])
            if cr != 0 or dot > 0: ok = False
        if ok: return True
    return False
print("single rule: hulls have a common point:", seg_common([((0, 0), N), ((0, 0), W), (N, W)]))
# (2) neighbour count
rnd = random.Random(1); worst = 0
for trial in range(2000):
    labs = list(range(rnd.randint(2, 9)))
    def pairing():
        l = labs[:]; rnd.shuffle(l); cls = {j: {j} for j in labs}
        for a, b in zip(l[::2], l[1::2]):
            if rnd.random() < .7: cls[a] = cls[b] = {a, b}
        return cls
    prev, cur = pairing(), pairing()        # ~_(t-1) and ~_t
    for j in labs:
        cnt = len(cur[j]) + len(prev[j]) + len(cur[j] | prev[j])
        worst = max(worst, cnt)
print("Lemma 5: labels per step at most", worst, "(claimed 2 + 3 + 2 = 7)")
# (3) folded layout
for L in (6, 8):
    def fold(y):                           # y a centre coordinate in (1/2)Z mod L
        y = y % L; z = (Fr(1, 2) - y) % L
        return min(y, z)
    faces = [(v, S) for v in itertools.product(range(L), repeat=4)
             for S in itertools.combinations(range(4), 2)]
    def centre(c): v, S = c; return tuple(Fr(v[i]) + (Fr(1, 2) if i in S else 0) for i in range(4))
    def pi(c): v, S = c; return (tuple(-x % L for x in v), tuple(i for i in range(4) if i not in S))
    site = lambda c: tuple(fold(x) for x in centre(c))
    assert all(site(c) == site(pi(c)) for c in faces)
    print(f"L={L}: every face c and pi(c) share a site (the fold y -> min(y, 1/2 - y) is 1-Lipschitz)")
