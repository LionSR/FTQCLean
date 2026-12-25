"""Malignant pairs of the |A_{pi/4}> preparation exRec of arXiv:quant-ph/0504218 (Fig. t_ancilla).

Usage: python3 -I tcount.py DIR A|B, where DIR/export.txt is the output of
`tools/lake.sh env lean tools/agp_counts/Export.lean` (the signatures of the library's error
correction and of its |0> encoder). A tests the logical class of the output, B its weight up to
stabilizers; both give the same count. See tools/agp_counts/README.md.
"""
import sys, itertools, ast, re
D = sys.argv[1]
txt = open(D + '/export.txt').read()
blocks = re.split(r'\n(?=\[)', txt.strip())
CL = [c for c, _ in ast.literal_eval(blocks[0])]
DEC = [d for _, d in ast.literal_eval(blocks[0])]
EC = [[[(t[0],) + t[1] for t in l] for l in u] for u in ast.literal_eval(blocks[1])]
ENC = ast.literal_eval(blocks[2])     # [e][p][fi] = word
PFL = [(t[0],) + t[1] for t in ast.literal_eval(blocks[3])]
assert len(EC) == 142 and len(ENC) == 18
syn = lambda w: CL[w] & 7
par = lambda w: bin(w).count('1') & 1
STAB = [w for w in range(128) if CL[w] == 0]
ZB = 127; assert CL[ZB] == 8

# stage vector: (x0,z0, a1x,a1z, c1x, c1f, b1x,b1z, ec1, a2x,a2z, c2x,c2f, b2x,b2z, ec2, rx,rz, cv)
# ec = (einnX, eresX, evX, einnZ, eresZ, evZ)
NS = 19
def vec(**kw):
    v = [0]*NS
    for k, val in kw.items(): v[K[k]] = val
    return tuple(v)
K = {n: i for i, n in enumerate('x0 z0 a1x a1z c1x c1f b1x b1z ec1 a2x a2z c2x c2f b2x b2z ec2 rx rz cv'.split())}
ZEC = (0,)*6

def xorv(a, b):
    return tuple((tuple(p ^ q for p, q in zip(s, t)) if isinstance(s, tuple) else s ^ t)
                 for s, t in zip(a, b))

locs = []  # (name, list of effect vectors)
def add(name, effs):
    effs = sorted(set(e for e in effs if e != ZERO))
    locs.append((name, effs))
ZERO = vec(ec1=ZEC, ec2=ZEC)
def V(**kw):
    kw.setdefault('ec1', ZEC); kw.setdefault('ec2', ZEC); return vec(**kw)

# data |0> encoder
# encL order: preps of qubits 0..6 first; qubits 0, 1, 3 in |+>: only Z after |+>, only X after |0>
for e in range(18):
    xs = range(8); zs = range(8)
    if e < 7:
        if e in (0, 1, 3): xs = [0]
        else: zs = [0]
    add(('enc', e), [V(x0=ENC[e][0][a], z0=ENC[e][1][b]) for a in xs for b in zs])
PAULI1 = [(1, 0), (0, 1), (1, 1)]
def cat_effects():
    # rows 0..6 cat, 7 verifier; ops in order
    ops = []
    ops += [('pp', 3), ('p0', 4), ('cx', 3, 4)]
    ops += [('p0', 2), ('p0', 5), ('cx', 3, 2), ('cx', 4, 5)]
    ops += [('p0', 1), ('p0', 6), ('cx', 2, 1), ('cx', 5, 6), ('w', 3), ('w', 4)]
    ops += [('p0', 0), ('p0', 7), ('cx', 1, 0), ('cx', 6, 7)] + [('w', q) for q in (2, 3, 4, 5)]
    ops += [('cx', 0, 7)] + [('w', q) for q in (1, 2, 3, 4, 5, 6)]
    ops += [('mz', 7)] + [('w', q) for q in range(7)]
    assert len(ops) == 36
    res = []
    for k, op in enumerate(ops):
        if op[0] == 'pp': faults = [((), (op[1],))]
        elif op[0] == 'p0': faults = [((op[1],), ())]
        elif op[0] == 'w': faults = [((op[1],) if a else (), (op[1],) if b else ()) for a, b in PAULI1]
        elif op[0] == 'mz': faults = ['flip']
        else:
            c, t = op[1], op[2]
            faults = []
            for xc, zc, xt, zt in itertools.product((0, 1), repeat=4):
                if xc or zc or xt or zt:
                    faults.append((tuple(q for q, b in ((c, xc), (t, xt)) if b), tuple(q for q, b in ((c, zc), (t, zt)) if b)))
        effs = []
        for f in faults:
            x = [0]*8; z = [0]*8; v = 0
            if f == 'flip': v = 1
            else:
                for q in f[0]: x[q] ^= 1
                for q in f[1]: z[q] ^= 1
            for op2 in ops[k+1:]:
                if op2[0] == 'cx':
                    c, t = op2[1], op2[2]; x[t] ^= x[c]; z[c] ^= z[t]
                elif op2[0] == 'mz': v ^= x[7]
            cx = sum(x[q] << q for q in range(7)); cz = sum(z[q] for q in range(7)) & 1
            effs.append((cx, cz, v))
        res.append((k, effs))
    return res
CAT = cat_effects()
for r in (1, 2):
    s = str(r)
    for k, effs in CAT:
        add(('cat' + s, k), [V(**{'c%sx' % s: cx, 'c%sf' % s: cz, 'cv': v << (r - 1)}) for cx, cz, v in effs])
    for i in range(7):   # T gates
        add(('T' + s, i), [V(**{'a%sx' % s: a << i, 'a%sz' % s: b << i}) for a, b in PAULI1])
    for i in range(7):   # CNOT cat -> data, Pauli after: cat X irrelevant, cat Z flips
        add(('cn' + s, i), [V(**{'b%sx' % s: xt << i, 'b%sz' % s: zt << i, 'c%sf' % s: zc})
                            for xc, zc, xt, zt in itertools.product((0, 1), repeat=4)])
    for i in range(7):   # cat X measurements
        add(('cm' + s, i), [V(**{'c%sf' % s: 1})])
    for i in range(7):   # T-dagger gates
        add(('Td' + s, i), [V(**{'b%sx' % s: a << i, 'b%sz' % s: b << i}) for a, b in PAULI1])
    for u in range(142):  # EC, the dual of the library order: fig X = lib Z picture
        effs = []
        for a in range(8):
            for b in range(8):
                eX = EC[u][1][a]; eZ = EC[u][0][b]
                effs.append(V(**{'ec' + s: eX + eZ}))
        add(('ec' + s, u), effs)
for i in range(7):
    add(('rest', i), [V(rx=a << i, rz=b << i) for a, b in PAULI1])

print('locations', len(locs), file=sys.stderr)

def subs(m):
    s = m
    while True:
        yield s
        if s == 0: return
        s = (s - 1) & m

W = lambda w: bin(w).count('1')
def minreps(x):
    m = min(W(x ^ t) for t in STAB)
    return [x ^ t for t in STAB if W(x ^ t) == m]

def bad(v, crit):
    if v[K['cv']]: return False
    for e in (v[K['ec1']], v[K['ec2']]):
        if CL[e[2]] or CL[e[5]]: return False
    x, z = v[0], v[1]
    def rnd(x, z, r, f0):
        o = 0 if r == 1 else 7
        ax, az, cx, cf, bx, bz, ec = v[2+o], v[3+o], v[4+o], v[5+o], v[6+o], v[7+o], v[8+o]
        reps = minreps(x)   # before T the ideal state is a code state
        cx = cx if bin(cx).count('1') <= 3 else cx ^ 127   # the cat state is fixed by X^7
        for y, s1 in ((y, t) for y in reps for t in subs(y)):
            x1 = y ^ ax; z1 = z ^ s1 ^ az
            f = cf ^ par(z1); x2 = x1 ^ cx
            for s2 in subs(x2):
                z3 = z1 ^ s2 ^ bz
                x3 = x2 ^ bx
                if syn(x3 ^ ec[0]) or syn(z3 ^ ec[3]): continue
                yield x3 ^ ec[0] ^ ec[1], z3 ^ ec[3] ^ ec[4], f
    for xa, za, f1 in rnd(x, z, 1, 0):
        for xb, zb, f2 in rnd(xa, za, 2, 0):
            if f1 != f2: continue
            xf = xb ^ v[K['rx']]; zf = zb ^ v[K['rz']]
            if crit == 'A':
                if DEC[xf] or DEC[zf] ^ f1: return True
            else:
                zf2 = zf ^ (ZB if f1 else 0)
                if min(bin((xf ^ s) | (zf2 ^ t)).count('1') for s in STAB for t in STAB) > 1: return True
    return False

import time
crit = sys.argv[2]
t0 = time.time()
single = [n for n, effs in locs if any(bad(e, crit) for e in effs)]
print('bad single faults', len(single), single[:5], file=sys.stderr)
cnt = 0; kinds = {}
for i in range(len(locs)):
    for j in range(i + 1, len(locs)):
        A, B = locs[i][1], locs[j][1]
        if any(bad(xorv(a, b), crit) for a in A for b in B):
            cnt += 1
            k = tuple(sorted((locs[i][0][0], locs[j][0][0]))); kinds[k] = kinds.get(k, 0) + 1
print(crit, 'malignant pairs', cnt, 'time', round(time.time() - t0))
for k, v in sorted(kinds.items(), key=lambda x: -x[1]): print(k, v)
