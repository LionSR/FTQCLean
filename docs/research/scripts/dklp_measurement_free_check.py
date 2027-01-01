"""Checks for docs/research/surface-memory/dklp_measurement_free.md. Random and exhaustive tests, not a proof.
(a) the layers: every qubit is in at most one gate per step;
(b) the frame circuit with random faults equals the phenomenological recursion with N, M, and N, M are zero
    where the cause sets of the note contain no fault; sizes kappa, beta of the cause sets;
(c) a small circuit on state vectors (two X checks, one CCZ) against the frame rule."""
import itertools, random
import numpy as np
rnd = random.Random(3); L, D = 3, 4
V = list(itertools.product(range(L), repeat=D))
def sh(v, i, s): return v[:i] + ((v[i]+s) % L,) + v[i+1:]
F = [(v, c) for v in V for c in itertools.combinations(range(D), 2)]
E1 = [(v, (i,)) for v in V for i in range(D)]
E3 = [(v, tuple(k for k in range(D) if k != i)) for v in V for i in range(D)]
BL = {(0,1):0,(0,2):1,(0,3):2,(1,0):1,(1,2):2,(1,3):0,(2,0):2,(2,1):0,(2,3):1,(3,0):0,(3,1):1,(3,2):2}
MATCH = {frozenset(c): m for m, p in enumerate((((0,1),(2,3)), ((0,2),(1,3)), ((0,3),(1,2)))) for c in p}
def nbr1(l, b, s):            # face met by the edge ancilla l in the layer (b, s)
    v, (i,) = l; j = next(j for j in range(D) if j != i and BL[i, j] == b)
    return (v if s == 0 else sh(v, j, -1), tuple(sorted((i, j))))
def dual(c): v, S = c; return (tuple(-x % L for x in v), tuple(k for k in range(D) if k not in S))
def nbr2(l, b, s): return dual(nbr1(dual(l), b, s))
def ctrl1(f, k): v, S = f; return (v, (S[k],))
def ctrl2(f, k): return dual(ctrl1(dual(f), k))
def m1(f): return MATCH[frozenset(f[1])]
def m2(f): return m1(dual(f))
# steps of a round: list of gates (kind, qubits); idle qubits get their own location
def idle(gs):
    used = [q for g in gs for q in g[1]]; assert len(used) == len(set(used))
    u = set(used); return gs + [('id', (q,)) for q in Q if q not in u]
Q = [('d', f) for f in F] + [('a', l) for l in E1] + [('b', l) for l in E3]
STEPS = [[('prep', (('a', l),)) for l in E1]]
STEPS += [[('cx', (('a', l), ('d', nbr1(l, b, s)))) for l in E1] for b in range(3) for s in (0, 1)]
STEPS += [[('h', (('a', l),)) for l in E1]]
STEPS += [[('ccz', (('a', ctrl1(f, 0)), ('a', ctrl1(f, 1)), ('d', f))) for f in F if m1(f) == m] for m in range(3)]
STEPS += [[('prep', (('b', l),)) for l in E3]]
STEPS += [[('cx', (('d', nbr2(l, b, s)), ('b', l))) for l in E3] for b in range(3) for s in (0, 1)]
STEPS += [[('ccx', (('b', ctrl2(f, 0)), ('b', ctrl2(f, 1)), ('d', f))) for f in F if m2(f) == m] for m in range(3)]
STEPS = [idle(gs) for gs in STEPS]
print('a ok; steps', len(STEPS), 'locations per round', sum(map(len, STEPS)))
inc1 = {l: [nbr1(l, b, s) for b in range(3) for s in (0, 1)] for l in E1}
inc2 = {l: [nbr2(l, b, s) for b in range(3) for s in (0, 1)] for l in E3}
assert all(len(set(x)) == 6 for x in list(inc1.values()) + list(inc2.values()))
def round_(z, x, faults):
    """z, x: errors on the data.  Values of ancillas: xa / za are the Pauli frame during extraction, then val."""
    X = {q: 0 for q in Q}; Z = {q: 0 for q in Q}
    for f in F: Z['d', f] = z[f]; X['d', f] = x[f]
    val = {}; rec = {}
    for t, gs in enumerate(STEPS):
        for g, (kind, qs) in enumerate(gs):
            if kind == 'prep': X[qs[0]] = Z[qs[0]] = 0
            elif kind == 'cx': c, d = qs; X[d] ^= X[c]; Z[c] ^= Z[d]
            elif kind == 'h': q = qs[0]; X[q], Z[q] = Z[q], X[q]
            elif kind == 'ccz': Z[qs[2]] ^= X[qs[0]] & X[qs[1]]
            elif kind == 'ccx': X[qs[2]] ^= X[qs[0]] & X[qs[1]]
            for q, (px, pz) in zip(qs, faults.get((t, g), ())): X[q] ^= px; Z[q] ^= pz
        if t == 7: r1 = {l: X['a', l] for l in E1}
        if t == 17: r2 = {l: X['b', l] for l in E3}
    return {f: Z['d', f] for f in F}, {f: X['d', f] for f in F}, r1, r2
# cause sets
of_q = {}
for t, gs in enumerate(STEPS):
    for g, (k, qs) in enumerate(gs):
        for q in qs: of_q.setdefault(q, []).append((t, g))
faces_of = {}
for l in E1:
    for f in inc1[l]: faces_of.setdefault(f, [[], []])[0].append(l)
for l in E3:
    for f in inc2[l]: faces_of.setdefault(f, [[], []])[1].append(l)
def cN1(f): return set(of_q['d', f]) | {p for l in faces_of[f][1] for p in of_q['b', l] if 11 <= p[0] <= 17} | \
    {p for k in (0, 1) for p in of_q['a', ctrl1(f, k)] if 8 <= p[0] <= 10}
def cN2(f): return set(of_q['d', f]) | {p for l in faces_of[f][0] for p in of_q['a', l] if 0 <= p[0] <= 6} | \
    {p for k in (0, 1) for p in of_q['b', ctrl2(f, k)] if 18 <= p[0] <= 20}
CN1 = {f: cN1(f) for f in F}; CN2 = {f: cN2(f) for f in F}
CM1 = {l: {p for p in of_q['a', l] if p[0] <= 7}.union(*(CN1[f] for f in inc1[l])) for l in E1}
CM2 = {l: {p for p in of_q['b', l] if 11 <= p[0] <= 17}.union(*(CN2[f] for f in inc2[l])) for l in E3}
allC = [CN1, CN2, CM1, CM2]
kappa = max(len(s) for C in allC for s in C.values()); cnt = {}
for C in allC:
    for s in C.values():
        for p in s: cnt[p] = cnt.get(p, 0) + 1
print('kappa', kappa, [max(map(len, C.values())) for C in allC], 'beta', max(cnt.values()))
def toom1(r): return {f: r[ctrl1(f, 0)] & r[ctrl1(f, 1)] for f in F}
def toom2(r): return {f: r[ctrl2(f, 0)] & r[ctrl2(f, 1)] for f in F}
big = 0
for trial in range(400):
    z = {f: int(rnd.random() < .1) for f in F}; x = {f: int(rnd.random() < .1) for f in F}
    rate = rnd.choice((0, 1e-4, 1e-3, 1e-2)); fl = {}
    for t, gs in enumerate(STEPS):
        for g, (k, qs) in enumerate(gs):
            if rnd.random() < rate or (rate == 1e-4 and rnd.random() < 1e-4):
                fl[t, g] = [(rnd.randrange(2), rnd.randrange(2)) for _ in qs]
    z1, x1, r1, r2 = round_(z, x, fl); S = set(fl)
    c1, c2 = toom1(r1), toom2(r2)
    N1 = {f: z1[f] ^ z[f] ^ c1[f] for f in F}; N2 = {f: x1[f] ^ x[f] ^ c2[f] for f in F}
    M1 = {l: (r1[l] + sum(z[f] ^ N1[f] for f in inc1[l])) % 2 for l in E1}
    M2 = {l: (r2[l] + sum(x[f] ^ N2[f] for f in inc2[l])) % 2 for l in E3}
    for N, C in ((N1, CN1), (N2, CN2), (M1, CM1), (M2, CM2)):
        for k, val in N.items(): assert not val or (C[k] & S)
    n = sum(sum(d.values()) for d in (N1, N2, M1, M2))
    if len(S) == 1: big = max(big, n)
print('b ok; most phenomenological faults seen for one circuit fault', big)
# (c) data 0..3, checks X0X1X2 and X1X2X3 (code: +1 eigenspace), ancillas 4,5, CCZ(4,5,1)
n = 6; I = np.arange(1 << n)
def bit(k): return (I >> k) & 1
def Xp(k, s): return s[I ^ (1 << k)]
def Zp(k, s): return s * (1 - 2*bit(k))
def CX(c, t, s): return s[np.where(bit(c) == 1, I ^ (1 << t), I)]
def H(k, s): return (s[I & ~(1 << k)] + (1 - 2*bit(k)) * s[I | (1 << k)]) / 2**.5
def CCZ(a, b, c, s): return s * (1 - 2*(bit(a) & bit(b) & bit(c)))
cks = [(0, 1, 2), (1, 2, 3)]
for trial in range(300):
    d = np.random.default_rng(trial); s = d.normal(size=16) + 1j*d.normal(size=16); J = np.arange(16)
    for ck in cks: m = sum(1 << q for q in ck); s = s + s[J ^ m]
    s /= np.linalg.norm(s); psi = np.zeros(64, complex); psi[:16] = s; st = psi.copy()
    X = [0]*n; Z = [0]*n
    def pauli(st, k, a, b):
        X[k] ^= a; Z[k] ^= b
        if b: st = Zp(k, st)
        if a: st = Xp(k, st)
        return st
    def noise(st, qs, q=.25):
        for k in qs:
            if rnd.random() < q: st = pauli(st, k, rnd.randrange(2), rnd.randrange(2))
        return st
    st = noise(st, range(4))
    for k in (4, 5): st = H(k, st)
    st = noise(st, range(6))
    for i in range(3):
        for a, ck in zip((4, 5), cks):
            t = ck[i]; st = CX(a, t, st); X[t] ^= X[a]; Z[a] ^= Z[t]; st = noise(st, (a, t))
    for k in (4, 5): st = H(k, st); X[k], Z[k] = Z[k], X[k]
    st = noise(st, range(6)); st = CCZ(4, 5, 1, st); Z[1] ^= X[4] & X[5]; st = noise(st, range(6))
    ref = psi
    for k in range(n):
        if Z[k]: ref = Zp(k, ref)
        if X[k]: ref = Xp(k, ref)
    assert abs(abs(np.vdot(ref, st)) - 1) < 1e-9
print('c ok')
