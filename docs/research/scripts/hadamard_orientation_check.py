"""Orientation of the Hadamard gate by duality, for dklp_logical_gates_theorem_a.md.

A face is (v, S), #S = 2, on (Z/L)^4. A Z error is stored at its face c. An X error on the face c is
stored at pi(c) = (-v, complement of S), as in FT/SweepRule/Unitary (`dualCell`).
Two ways to relabel the qubits after a Hadamard gate on every qubit:
  pi  (v, S) -> (-v, S^c)            a point reflection
  phi (v, S) -> (v + e_S, S^c)       a translation of the centre by (1,1,1,1)/2 (Ponarovsky, Def. 4.31)
(a) The stored arrays after H: with pi they are exchanged; with phi they are exchanged and reflected.
(b) In a plane Toom's rule is the majority of a site and its two backward neighbours. Rounds with
    alternating reflections, as phi in every round would give: do finite islands disappear?
"""
import itertools
import numpy as np
L = 5
SETS = [frozenset(s) for s in itertools.combinations(range(4), 2)]
FULL = frozenset(range(4))
neg = lambda v: tuple(-a % L for a in v)
add = lambda v, S, k=1: tuple((a + k * (i in S)) % L for i, a in enumerate(v))
pi = lambda c: (neg(c[0]), FULL - c[1])
phi = lambda c: (add(c[0], c[1]), FULL - c[1])
faces = [(v, S) for v in itertools.product(range(L), repeat=4) for S in SETS]
# a Z error at c becomes an X error at r(c), stored at pi(r(c)); an X error stored at c sits on pi(c),
# becomes a Z error at r(pi(c)), stored there.
assert all(pi(pi(c)) == c and pi(pi(c)) == c for c in faces)
for name, r in (("pi", pi), ("phi", phi)):
    zx = {c: pi(r(c)) for c in faces}; xz = {c: r(pi(c)) for c in faces}
    same = all(zx[c] == c and xz[c] == c for c in faces)
    refl = all(zx[(v, S)] == (neg(add(v, S)), S) for v, S in faces)
    print(f"{name}: arrays exchanged without moving a cell: {same}; reflected (v,S)->(-v-e_S,S): {refl}")
def edges(c):                      # boundary of a face
    v, S = c; i, j = sorted(S)
    return {(v, i), (add(v, {j}), i), (v, j), (add(v, {i}), j)}
def cof(v, i):                     # the faces of an edge
    return {(w, frozenset({i, j})) for j in range(4) if j != i for w in (v, add(v, {j}, -1))}
def cube(v, T): return {(add(v, {i}) if s else v, frozenset(T - {i})) for i in T for s in (0, 1)}
cubes = {frozenset(cube(v, frozenset(T))) for v in itertools.product(range(L), repeat=4)
         for T in itertools.combinations(range(4), 3)}
for name, r in (("pi", pi), ("phi", phi)):
    ok = all(frozenset(map(r, cof(v, i))) in cubes for v in itertools.product(range(L), repeat=4)
             for i in range(4))
    print(f"{name}: X checks (faces of an edge) go to Z checks (faces of a 3-cell): {ok}")
def toom(a, s):                    # majority of a site and its neighbours at -s e_1, -s e_2
    b, c = np.roll(a, s, 0), np.roll(a, s, 1)
    return (a & b) | (a & c) | (b & c)
def life(a, alternate, T=2000):
    seen = set()
    for t in range(T):
        if not a.any(): return t
        a = toom(a, -1 if alternate and t % 2 else 1)
        if t % 2:
            k = a.tobytes()
            if k in seen: return None
            seen.add(k)
    return None
for r in (4, 8, 16):
    n = 4 * r + 16; x, y = np.indices((n, n)) - n // 2
    for shape, a in (("square", (abs(x) <= r) & (abs(y) <= r)), ("diamond", abs(x) + abs(y) <= r),
                     ("hexagon", (abs(x) <= r) & (abs(y) <= r) & (abs(x + y) <= r)),
                     ("other hexagon", (abs(x) <= r) & (abs(y) <= r) & (abs(x - y) <= r))):
        print(f"radius {r:2} {shape:14}: rounds to vanish, one direction {life(a.copy(), False)}, "
              f"alternating {life(a.copy(), True)}")
