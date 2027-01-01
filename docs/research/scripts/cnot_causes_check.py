"""Causes of the faults of the reduced model for two measurement-free memories with CNOT gates.

The frame rules are those of FTQCLean/FT/LocalDecoder/SweepRule/Unitary/Frame.lean (`act`, `run`, `half`, `conj`),
the relation is `Rel` of Reduction.lean. Two blocks run in parallel. At the beginning of the round t
(before the half round 2t) a transversal CNOT gate acts on the data, in the direction gates[t].

Claim: every new error and every measurement error of the block j, in the sector s, has a cause
(h, m, q) with a nonzero Pauli error in one of the two blocks, and the relation `Rel s h m q t d` does
not mention the block. Checked for single Pauli errors at all steps of a half round, in both blocks,
at all cells with a base vertex among a few, and for random sets of errors, which test the nonlinear
rule. The full run takes 10 minutes; an argument sets the number of random sets. The new errors are defined by E' = A (E + correction) + N, A the action of the gate on labels.
"""
import itertools
import random
import sys

import numpy as np

L = 4
PAR = [[1, 2, 3], [3, 0, 2], [1, 3, 0], [0, 1, 2]]
V = list(itertools.product(range(L), repeat=4))
SUBS = [frozenset(c) for k in range(5) for c in itertools.combinations(range(4), k)]
FACES = [S for S in SUBS if len(S) == 2]
EDGES = [S for S in SUBS if len(S) == 1]
SI = {S: n for n, S in enumerate(SUBS)}
FULL = frozenset(range(4))
MAT = [[frozenset({0, m + 1}), FULL - {0, m + 1}] for m in range(3)]
STEP = {1: ('cx', 0, 0), 2: ('cx', 0, 1), 3: ('cx', 1, 0), 4: ('cx', 1, 1), 5: ('cx', 2, 0),
        6: ('cx', 2, 1), 7: ('had',), 8: ('ccz', 0), 9: ('ccz', 1), 10: ('ccz', 2), 0: ('prep',)}

# A frame is an array [k, S, v0, v1, v2, v3], k = 0 for Z and 1 for X errors.
SHAPE = (2, 16) + (L,) * 4


def sh(a, j, n):
    """x -> a(x + n e_j)"""
    return np.roll(a, -n, axis=j)


def act(m, S):
    st = STEP[m]
    T = S.copy()
    if st[0] == 'prep':
        for e in EDGES:
            T[:, SI[e]] = 0
    elif st[0] == 'cx':
        _, b, s = st
        for i in range(4):
            j = PAR[i][b]
            f, e = SI[frozenset({i, j})], SI[frozenset({i})]
            T[0, e] ^= sh(S[0, f], j, -s)
            T[1, f] ^= sh(S[1, e], j, s)
    elif st[0] == 'had':
        for e in EDGES:
            T[0, SI[e]], T[1, SI[e]] = S[1, SI[e]], S[0, SI[e]]
    else:
        for F in MAT[st[1]]:
            i, j = sorted(F)
            T[0, SI[F]] ^= S[1, SI[frozenset({i})]] & S[1, SI[frozenset({j})]]
    return T


def neg(a):
    for ax in range(4):
        a = np.roll(np.flip(a, axis=ax), 1, axis=ax)
    return a


def conj(S):
    T = np.zeros_like(S)
    for k in range(2):
        for F in SUBS:
            T[k, SI[F]] = neg(S[1 - k, SI[FULL - F]])
    return T


def boundary(E):
    """on edges only"""
    B = np.zeros((16,) + (L,) * 4, dtype=np.uint8)
    for i in range(4):
        for j in range(4):
            if j != i:
                f = E[SI[frozenset({i, j})]]
                B[SI[frozenset({i})]] ^= f ^ sh(f, j, -1)
    return B


def correction(r):
    C = np.zeros((16,) + (L,) * 4, dtype=np.uint8)
    for F in FACES:
        i, j = sorted(F)
        C[SI[F]] = r[SI[frozenset({i})]] & r[SI[frozenset({j})]]
    return C


def data(E):
    D = np.zeros_like(E)
    for F in FACES:
        D[SI[F]] = E[SI[F]]
    return D


def add(v, j, n):
    w = list(v)
    w[j] = (w[j] + n) % L
    return tuple(w)


def edg(q):
    v, S = q
    return {(add(v, j, s), S - {j}) for j in S for s in (0, 1)}


def cof(q):
    v, S = q
    return {(add(v, j, -s), S | {j}) for j in FULL - S for s in (0, 1)}


def fwd(q):
    v, S = q
    return {(v, S | {j}) for j in FULL - S}


def dual(c):
    return tuple(-x % L for x in c[0]), FULL - c[1]


def effects(s, h, m, q):
    """all (t, d) with Rel s h m q t d"""
    n = len(q[1])
    out = set()
    if (h - s) % 2 == 0:
        M = edg(q) if n == 2 and m <= 6 else {q} if n == 1 and m <= 7 else set()
        W = {q} if n == 2 else fwd(q) if n == 1 and m >= 8 else set()
        out |= {((h - s) // 2, d) for d in M} | {((h + 2 - s) // 2, d) for d in W}
    else:
        U = {q} if n == 2 else cof(q) if n == 1 and m <= 6 else set()
        out |= {((h + 1 - s) // 2, dual(d)) for d in U}
    return out


def gate(g, x, z):
    """X_b += X_a, Z_a += Z_b for the control a = g; x, z are pairs of arrays"""
    if g is None:
        return list(x), list(z)
    a, b = g, 1 - g
    x, z = list(x), list(z)
    x[b], z[a] = x[b] ^ x[a], z[a] ^ z[b]
    return x, z


def simulate(errors, gates, H, model=None):
    """errors: list of (block, h, m, k, q). Returns the faults (s, t, d) of the reduced model.
    `model` are the gates in the reduced model, by default those of the circuit."""
    model = gates if model is None else model
    P = {}
    for (j, h, m, k, q) in errors:
        P.setdefault((j, h, m), []).append((k, q))
    st = [np.zeros(SHAPE, dtype=np.uint8) for _ in range(2)]
    obs, rec = {}, {}
    for h in range(H):
        if h % 2 == 0:
            x, z = gate(gates[h // 2], [data(S[1]) for S in st], [data(S[0]) for S in st])
            for j in range(2):
                for F in FACES:
                    st[j][0, SI[F]], st[j][1, SI[F]] = z[j][SI[F]], x[j][SI[F]]
        for j in range(2):
            S = st[j]
            obs[j, h] = data(S[0])
            for m in range(11):
                if m == 8:
                    rec[j, h] = S[1].copy()
                S = act(m, S)
                for (k, q) in P.get((j, h, m), []):
                    S[(k, SI[q[1]]) + q[0]] ^= 1
            st[j] = conj(S)
    out = set()

    def collect(s, t, A):
        for idx in np.argwhere(A):
            out.add((s, t, (tuple(int(x) for x in idx[1:]), SUBS[idx[0]])))
    for s in range(2):
        for j in range(2):
            collect(s, 0, obs[j, s])
        for t in range((H - s) // 2):
            h = 2 * t + s
            for j in range(2):
                meas = np.zeros((16,) + (L,) * 4, dtype=np.uint8)
                bd = boundary(obs[j, h])
                for e in EDGES:
                    meas[SI[e]] = rec[j, h][SI[e]] ^ bd[SI[e]]
                collect(s, t, meas)
            if h + 2 < H:
                E = [obs[j, h] ^ correction(rec[j, h]) for j in range(2)]
                x, z = gate(model[t + 1], E, E)
                E = z if s == 0 else x
                for j in range(2):
                    collect(s, t + 1, obs[j, h + 2] ^ E[j])
    return out


def check(errors, gates, H):
    allowed = {(s,) + e for (_, h, m, _, q) in errors for s in range(2) for e in effects(s, h, m, q)}
    bad = simulate(errors, gates, H) - allowed
    return bad


def main():
    random.seed(1)
    H = 8
    trials = int(sys.argv[1]) if len(sys.argv) > 1 else 1500
    cells = [(v, S) for v in [(0, 0, 0, 0), (1, 0, 3, 2)] for S in EDGES + FACES]
    n = 0
    for gates in ([0] * 5, [1] * 5, [0, 1, 0, 1, 0], [None, 0, None, 1, 1]):
        for j, h, m, k, q in itertools.product(range(2), (1, 2, 3, 4), range(11), range(2), cells):
            bad = check([(j, h, m, k, q)], gates, H)
            n += 1
            if bad:
                sys.exit(f"FAIL {gates} {(j, h, m, k, q)} {sorted(bad, key=str)[:3]}")
    print("single errors:", n, "ok")
    n = 0
    allc = [(v, S) for v in V for S in EDGES + FACES]
    small = [(v, S) for v in itertools.product(range(2), repeat=4) for S in EDGES + FACES]
    for trial in range(trials):
        pool = small if trial % 2 else allc
        errs = [(random.randrange(2), random.randrange(7), random.randrange(11), random.randrange(2),
                 random.choice(pool)) for _ in range(random.choice([2, 5, 20, 100]))]
        gates = [random.choice([None, 0, 1]) for _ in range(5)]
        bad = check(errs, gates, H)
        n += 1
        if bad:
            sys.exit(f"FAIL random {gates} {sorted(bad, key=str)[:3]}")
    print("random sets of errors:", n, "ok")
    # a control: if the reduced model forgets the gates, an island of errors that needs several
    # rounds is copied to the other block without a cause
    errs = [(1, 0, 9, 0, ((a, b, 0, 0), frozenset({0, 1}))) for a in range(3) for b in range(3)]
    allowed = {(s,) + e for (_, h, m, _, q) in errs for s in range(2) for e in effects(s, h, m, q)}
    bad = simulate(errs, [None, None, 0, 0, 0], H, model=[None] * 5) - allowed
    print("control without gates in the model:", "fails as it should" if bad else "DOES NOT FAIL")
    print("the same with the gates:", "FAIL" if check(errs, [None, None, 0, 0, 0], H) else "ok")


if __name__ == "__main__":
    main()
