"""Verified ancilla preparations and Steane EC for the [[17,1,5]] color code.

Builds the circuits of the distance-5 design and runs the exhaustive check of every set of at
most two faults (check2.cpp through run2.run_dec2).  Usage:

    python3 design.py zero SEED      # |0bar> preparation ZERO, random encoders from SEED
    python3 design.py plus SEED      # |+bar> preparation PLUS (Hadamard dual)
    python3 design.py ec SEED        # Steane EC: one PLUS round (X), one ZERO round (Z)
    python3 design.py fixed NAME     # deterministic encoder mixes: allF, mix1, mix2
    python3 design.py neg NAME SEED  # negative designs: XZ, XXZZ, ZZXX, X2Z2pre1, X3Z3pre1, unverified
"""
import random, sys
from run2 import *

# ---------- encoders ----------
def gen_matrix(rows, cols):
    """Systematic generator of span(rows) with pivots chosen in the column order `cols`."""
    rows = list(rows); R = []; piv = []
    for c in cols:
        if not rows: break
        k = next((i for i in range(len(rows)) if rows[i] >> c & 1), None)
        if k is None: continue
        r = rows.pop(k)
        rows = [x ^ r if x >> c & 1 else x for x in rows]
        R = [x ^ r if x >> c & 1 else x for x in R]
        R.append(r); piv.append(c)
    return list(zip(piv, R))

def rand_enc(st, rng, kind=None):
    """Random encoder of st ('0' or '+'): 'F' fan-out of the span of the state's X-stabilizer
    rows, 'D' Hadamard dual of a fan-out; random pivots and random CNOT order."""
    if kind is None: kind = rng.choice('FD')
    rows = (Crows if st == '0' else Crows + [ONE]) if kind == 'F' else \
        (Crows + [ONE] if st == '0' else Crows)
    while True:
        cols = rng.sample(range(17), 17)
        PR = gen_matrix(rows, cols)
        if PR is not None and len(PR) == len(rows): break
    cn = [(p, q) for p, r in PR for q in range(n) if q != p and r >> q & 1]
    rng.shuffle(cn)
    piv = set(p for p, _ in PR)
    def f(c, qs):
        for i, q in enumerate(qs):
            if kind == 'F': c.add('PP' if i in piv else 'P0', q)
            else: c.add('P0' if i in piv else 'PP', q)
        for p, t in cn:
            if kind == 'F': c.add('CX', qs[p], qs[t])
            else: c.add('CX', qs[t], qs[p])
    return f

# deterministic encoders: RREF pivots, natural CNOT order
ENC = {
    ('0', 'F'): lambda c, q: enc_fanout(c, q, Crows),
    ('0', 'D'): lambda c, q: enc_dual(c, q, Crows + [ONE]),
    ('+', 'F'): lambda c, q: enc_fanout(c, q, Crows + [ONE]),
    ('+', 'D'): lambda c, q: enc_dual(c, q, Crows),
}

def anc(c, st, spec, rng=None):
    """Recursive verified ancilla.  spec = (enc, [(typ, childspec), ...]) with enc in
    {None (random from rng), 'F', 'D'}; typ 'X': CNOT A->B then measZ B (detects X errors of A);
    typ 'Z': CNOT B->A then measX B (detects Z errors of A).  Each checker block B is itself
    prepared by childspec before it is used."""
    e, checks = spec
    A = c.q(17)
    if e is None: rand_enc(st, rng)(c, A)
    else: ENC[(st, e)](c, A)
    for typ, ch in checks:
        B = anc(c, st, ch, rng)
        if typ == 'X': transv(c, A, B); meas(c, 'MZ', B)
        else: transv(c, B, A); meas(c, 'MX', B)
    return A

L = (None, [])
XG = (None, [('X', L), ('X', L)]); ZG = (None, [('Z', L), ('Z', L)])
ZERO = (None, [('X', L), ('X', L), ('Z', XG), ('Z', XG)])
PLUS = (None, [('Z', L), ('Z', L), ('X', ZG), ('X', ZG)])

LF = ('F', []); LD = ('D', [])
FIXED = {
    'allF': ('F', [('X', LF), ('X', LF), ('Z', ('F', [('X', LF), ('X', LF)])),
                   ('Z', ('F', [('X', LF), ('X', LF)]))]),
    'mix1': ('F', [('X', LF), ('X', LD), ('Z', ('F', [('X', LF), ('X', LD)])),
                   ('Z', ('D', [('X', LF), ('X', LD)]))]),
    'mix2': ('D', [('X', LF), ('X', LD), ('Z', ('F', [('X', LF), ('X', LD)])),
                   ('Z', ('D', [('X', LF), ('X', LD)]))]),
}
X1 = (None, [('X', L)])
NEG = {
    'unverified': L,
    'XZ': (None, [('X', L), ('Z', L)]),
    'XXZZ': (None, [('X', L), ('X', L), ('Z', L), ('Z', L)]),
    'ZZXX': (None, [('Z', L), ('Z', L), ('X', L), ('X', L)]),
    'X2Z2pre1': (None, [('X', L), ('X', L), ('Z', X1), ('Z', X1)]),
    'X3Z3pre1': (None, [('X', L)] * 3 + [('Z', X1)] * 3),
}

def prep_test(st, spec, rng, name):
    c = Circ(); A = anc(c, st, spec, rng)
    sg, nd = prep_singles(c, A)
    out = run_dec2(sg, 'zero' if st == '0' else 'plus', show=False)
    print(name, 'q', c.nq, 'ops', len(c.ops), 'dets', nd, out.strip().split('\n')[-1], flush=True)
    return out

def ec_test(seed):
    rng = random.Random(seed)
    c = Circ(); D = c.q(17)
    A = anc(c, '+', PLUS, rng); transv(c, D, A); meas(c, 'MZ', A)
    B = anc(c, '0', ZERO, rng); transv(c, B, D); meas(c, 'MX', B)
    sg, nr, nd = ec_singles(c, D)
    out = run_dec2(sg, 'V', show=False)
    print('ec', seed, 'q', c.nq, 'ops', len(c.ops), 'rest', nr, 'dets', nd,
          out.strip().split('\n')[-1], flush=True)
    return out

if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'zero': prep_test('0', ZERO, random.Random(int(sys.argv[2])), 'zero')
    elif cmd == 'plus': prep_test('+', PLUS, random.Random(int(sys.argv[2])), 'plus')
    elif cmd == 'ec': ec_test(int(sys.argv[2]))
    elif cmd == 'fixed': prep_test('0', FIXED[sys.argv[2]], None, sys.argv[2])
    elif cmd == 'neg':
        prep_test('0', NEG[sys.argv[2]], random.Random(int(sys.argv[3])), sys.argv[2])
