# Pauli-frame simulator of non-adaptive CSS fragments, fault model of FTQCLean Tower:
# a fault at a location is a nonzero Pauli on the qubits of that location, applied after the
# operation (for a measurement: before the readout, i.e. it flips the outcome).
import itertools, collections

n = 17
faces = [[0,1,2,3,4,5,6,7],[8,9,10,11],[0,7,8,9],[1,2,12,13],[3,4,14,15],[2,3,12,14],[6,7,9,10],[4,5,15,16]]
Crows = [sum(1 << q for q in f) for f in faces]
ONE = (1 << n) - 1

def rref(rows, nbits=n):
    rows = [r for r in rows]; piv = []; r = 0
    for c in range(nbits):
        k = next((i for i in range(r, len(rows)) if rows[i] >> c & 1), None)
        if k is None: continue
        rows[r], rows[k] = rows[k], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i] >> c & 1: rows[i] ^= rows[r]
        piv.append(c); r += 1
    return rows[:r], piv

def reducer(rows):
    R, piv = rref(rows)
    def red(v):
        for r, p in zip(R, piv):
            if v >> p & 1: v ^= r
        return v
    return red, R, piv

redC, RC, pivC = reducer(Crows)            # mod C (dim 8)
redD, RD, pivD = reducer(Crows + [ONE])    # mod C^perp = C + 1 (dim 9)

def pc(x): return bin(x).count('1')

def syn(v):
    return sum(((pc(v & r) & 1) << i) for i, r in enumerate(Crows))

# ---------- circuits ----------
# op: (kind, a, b) kind in 'P0','PP','CX','MZ','MX','W'
class Circ:
    def __init__(self):
        self.ops = []; self.nq = 0
    def q(self, k=1):
        s = self.nq; self.nq += k; return list(range(s, s + k))
    def add(self, *o): self.ops.append(o)

def enc_fanout(c, qs, rows, plus_on_pivot=True):
    """Encode span(rows) superposition (|0bar> for rows=C, |+bar> for rows=C+1) by fan-out."""
    R, piv = rref(rows)
    for i, qq in enumerate(qs):
        c.add('PP' if i in piv else 'P0', qq)
    for r, p in zip(R, piv):
        for i in range(n):
            if i != p and r >> i & 1: c.add('CX', qs[p], qs[i])

def enc_dual(c, qs, rows_other):
    """H-conjugate of enc_fanout(rows_other): prepares the dual-span state.
    rows_other = C gives |+bar> (H|0bar>), rows_other = C+1 gives |0bar>."""
    R, piv = rref(rows_other)
    for i, qq in enumerate(qs):
        c.add('P0' if i in piv else 'PP', qq)
    for r, p in zip(R, piv):
        for i in range(n):
            if i != p and r >> i & 1: c.add('CX', qs[i], qs[p])

def transv(c, A, B):
    for a, b in zip(A, B): c.add('CX', a, b)

def meas(c, k, A):
    for a in A: c.add(k, a)

# ---------- propagation ----------
def prop(ops, start, x, z, nmeas_index):
    """propagate frame (x,z) (ints over qubits) through ops[start:]; return (x,z,flips)"""
    fl = 0
    for i in range(start, len(ops)):
        o = ops[i]; k = o[0]
        if k == 'CX':
            c, t = o[1], o[2]
            if x >> c & 1: x ^= 1 << t
            if z >> t & 1: z ^= 1 << c
        elif k == 'MZ':
            if x >> o[1] & 1: fl ^= 1 << nmeas_index[i]
        elif k == 'MX':
            if z >> o[1] & 1: fl ^= 1 << nmeas_index[i]
    return x, z, fl

def analyse(c, out, inp=None):
    """single-fault table.  out: list of 17 qubits (output block).  inp: input block (EC) or None.
    Returns dict with measurement index, detector matrix, fault list of (loc, xpart_sig, zpart_sig)."""
    ops = c.ops
    midx = {}; ml = []
    for i, o in enumerate(ops):
        if o[0] in ('MZ', 'MX'): midx[i] = len(ml); ml.append(i)
    return ops, midx, ml

def detectors(c, inp=None):
    """Basis of deterministic parities of the record (as ints over measurement indices).
    Back-propagate each measured operator to the start."""
    ops = c.ops
    midx = {}; ml = []
    for i, o in enumerate(ops):
        if o[0] in ('MZ', 'MX'): midx[i] = len(ml); ml.append(i)
    prepk = {}
    for o in ops:
        if o[0] in ('P0', 'PP'): prepk[o[1]] = o[0]
    inpos = {q: j for j, q in enumerate(inp)} if inp else {}
    vecs = []
    for i in ml:
        o = ops[i]; typ = 'Z' if o[0] == 'MZ' else 'X'
        v = 1 << o[1]
        # backward through ops[:i]
        for j in range(i - 1, -1, -1):
            p = ops[j]
            if p[0] == 'CX':
                cc, t = p[1], p[2]
                if typ == 'Z':
                    if v >> t & 1: v ^= 1 << cc
                else:
                    if v >> cc & 1: v ^= 1 << t
        # classify residual operator at start: qubits prepared (absorbed or random) / input
        rnd = 0; data = 0
        for q in range(c.nq):
            if v >> q & 1:
                if q in inpos: data |= 1 << inpos[q]
                elif (typ == 'Z' and prepk.get(q) == 'PP') or (typ == 'X' and prepk.get(q) == 'P0'):
                    rnd |= 1 << q
        vecs.append((typ, rnd, data))
    # find kernel: combos with rnd = 0 and data in C (stabilizer of input; same for X and Z)
    # use key = (typ, rnd, redC(data)) -> need sum zero; types separate
    dets = []
    for typ in 'ZX':
        idx = [k for k, v in enumerate(vecs) if v[0] == typ]
        piv = {}
        for k in idx:
            _, rnd, data = vecs[k]
            vec = rnd | (redC(data) << c.nq); comb = 1 << k
            while vec:
                h = vec.bit_length() - 1
                if h in piv:
                    vec ^= piv[h][0]; comb ^= piv[h][1]
                else:
                    piv[h] = (vec, comb); break
            if vec == 0: dets.append(comb)
    return dets, midx, ml

def single_faults(c, out, dets, midx):
    """list of (loc, X-signature, Z-signature) per qubit-type fault component:
       returns for each location the list of possible (detbits, xres, zres) over the nonzero Paulis."""
    ops = c.ops
    outpos = {q: j for j, q in enumerate(out)}
    def restr(v):
        r = 0
        for q, j in outpos.items():
            if v >> q & 1: r |= 1 << j
        return r
    def detbits(fl):
        return sum(((pc(fl & d) & 1) << k) for k, d in enumerate(dets))
    cache = {}
    def comp(i, xq, zq):
        key = (i, xq, zq)
        if key in cache: return cache[key]
        x = 0; z = 0
        for q in xq: x |= 1 << q
        for q in zq: z |= 1 << q
        # fault after op i, except measurement: before readout -> include flip at i
        start = i + 1
        X, Z, fl = prop(ops, start, x, z, midx)
        o = ops[i]
        if o[0] == 'MZ' and x >> o[1] & 1: fl ^= 1 << midx[i]
        if o[0] == 'MX' and z >> o[1] & 1: fl ^= 1 << midx[i]
        r = (detbits(fl), restr(X), restr(Z))
        cache[key] = r; return r
    res = []
    for i, o in enumerate(ops):
        qs = [o[1]] if o[0] != 'CX' else [o[1], o[2]]
        sigs = set()
        for pa in itertools.product(range(4), repeat=len(qs)):
            if all(a == 0 for a in pa): continue
            d = 0; xr = 0; zr = 0
            for q, a in zip(qs, pa):
                if a & 1:
                    s = comp(i, (q,), ()); d ^= s[0]; xr ^= s[1]; zr ^= s[2]
                if a & 2:
                    s = comp(i, (), (q,)); d ^= s[0]; xr ^= s[1]; zr ^= s[2]
            sigs.add((d, xr, zr))
        res.append((i, sigs))
    return res
