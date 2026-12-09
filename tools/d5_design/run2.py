import os, subprocess
from sim import *
# the compiled exhaustive checker (see README.md: g++ -O2 -o check2 check2.cpp)
BIN = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'check2')
def redspec(name, rows):
    R, piv = rref(rows)
    return f"{name} {len(R)}\n" + "".join(f"{p} {r}\n" for r, p in zip(R, piv))
RROWS = {'C': Crows, 'D': Crows + [ONE]}
TGT = {'zero': ('C', 'D', [(0,0),(ONE,0)]), 'plus': ('D', 'C', [(0,0),(0,ONE)]),
       'V': ('C', 'C', [(0,0),(ONE,0),(0,ONE),(ONE,ONE)])}
# linear lift: syndrome (16 bits: low 8 = X-syndrome i.e. syn(x), high 8 = syn(z)) -> (x,z)
def _lift_table():
    # find vectors with unit syndromes
    basis = {}
    for v in range(1 << 17):
        s = syn(v)
        if s and (s & (s - 1)) == 0 and s not in basis: basis[s] = v
        if len(basis) == 8: break
    return [basis[1 << i] for i in range(8)]
LIFT = _lift_table()
def lift8(s):
    v = 0
    for i in range(8):
        if s >> i & 1: v ^= LIFT[i]
    return v
def lift(s16): return lift8(s16 & 255), lift8(s16 >> 8)
def run_dec2(singles, target, tgtw=2, show=True, binary=None):
    """singles: iterable of (rest:int, r1:int16, x, z, kind) ; residual already lifted"""
    tx, tz, Ls = TGT[target]
    S = set()
    for rest, r1, x, z, k in singles:
        S.add((rest, r1, redC(x), redC(z), k))
    S.discard((0, 0, 0, 0, 1))
    s = f"{tgtw}\n" + redspec('TX', RROWS[tx]) + redspec('TZ', RROWS[tz]) + redspec('NX', RROWS['D']) + redspec('NZ', RROWS['D'])
    s += f"{len(Ls)}\n" + "".join(f"{redC(a)} {redC(b)}\n" for a, b in Ls)
    s += f"S {len(S)}\n"
    M = (1 << 64) - 1
    for rest, r1, x, z, k in S:
        assert rest < 1 << 256
        s += f"{rest & M} {(rest >> 64) & M} {(rest >> 128) & M} {(rest >> 192) & M} {r1} {x} {z} {k}\n"
    out = subprocess.run([binary or BIN], input=s, capture_output=True, text=True).stdout
    if show: print(out.strip().split('\n')[-1], flush=True)
    return out

def ec_singles(c, data):
    """EC fragment: data = list of 17 data qubits (input & output). Returns singles list and info."""
    dets, midx, ml = detectors(c, inp=data)
    sf = single_faults(c, data, dets, midx)
    nd = len(dets)
    # flips of detectors by input errors: propagate input error from the start
    def flips_of(x, z):
        X, Z, fl = prop(c.ops, 0, x, z, midx)
        d = sum(((pc(fl & dd) & 1) << k) for k, dd in enumerate(dets))
        return d, X, Z
    inb = []  # (detbits, syndrome16)
    for j, q in enumerate(data):
        d, _, _ = flips_of(1 << q, 0); inb.append((d, syn(1 << j)))
        d, _, _ = flips_of(0, 1 << q); inb.append((d, syn(1 << j) << 8))
    # find P (16 combos of detectors) with P(d_e) = synd(e), and K = left null space
    # Solve: treat each detector-combination w (nd bits) as functional w.d (parity).
    # Columns: inputs j: column vector d_j (nd bits). Want w with w.d_j = target bit_j.
    # Row-reduce the matrix whose rows are detectors i, columns inputs j: A[i][j] = d_j bit i.
    A = []
    for i in range(nd):
        row = 0
        for j, (d, s) in enumerate(inb):
            if d >> i & 1: row |= 1 << j
        A.append(row)
    # gaussian elimination on rows of A, tracking combos
    piv = {}; null = []
    for i in range(nd):
        v = A[i]; comb = 1 << i
        while v:
            h = v.bit_length() - 1
            if h in piv: v ^= piv[h][0]; comb ^= piv[h][1]
            else: piv[h] = (v, comb); break
        if v == 0: null.append(comb)
    # for each syndrome bit k: target row t_k (over inputs j): bit j = synd_j bit k
    P = []
    for k in range(16):
        t = 0
        for j, (d, s) in enumerate(inb):
            if s >> k & 1: t |= 1 << j
        comb = 0; v = t
        while v:
            h = v.bit_length() - 1
            assert h in piv, "syndrome not readable"
            v ^= piv[h][0]; comb ^= piv[h][1]
        P.append(comb)
    def conv(d):
        r1 = sum(((pc(d & p) & 1) << k) for k, p in enumerate(P))
        rest = sum(((pc(d & w) & 1) << k) for k, w in enumerate(null))
        return rest, r1
    singles = []
    for i, ss in sf:
        for (d, x, z) in ss:
            rest, r1 = conv(d); lx, lz = lift(r1)
            singles.append((rest, r1, x ^ lx, z ^ lz, 1))
    for j, q in enumerate(data):
        for a in (1, 2, 3):
            x = (1 << j) if a & 1 else 0; z = (1 << j) if a & 2 else 0
            d = 0
            if a & 1: d ^= inb[2 * j][0]
            if a & 2: d ^= inb[2 * j + 1][0]
            rest, r1 = conv(d); lx, lz = lift(r1)
            assert rest == 0
            singles.append((rest, r1, x ^ lx, z ^ lz, 2))
    return singles, len(null), len(dets)

def prep_singles(c, out):
    dets, midx, ml = detectors(c)
    sf = single_faults(c, out, dets, midx)
    return [(d, 0, x, z, 1) for i, ss in sf for (d, x, z) in ss], len(dets)
