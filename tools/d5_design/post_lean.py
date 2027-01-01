"""Lean data of the postselected preparation `XZ_X` (`A, X, Z(X)`) of the [[17,1,5]] color code
for `FTQCLean/FT/Tower/Codes/D5/PostData.lean`.

Builds the |0bar> preparation of `post_design.py XZ_X 0` (random encoders from seed 0; the output
block is qubits 0..16, the ancillas 17..67) and its Hadamard dual, the |+bar> preparation
(preparations of |0> and |+> exchanged, every CNOT reversed, measurements of Z and X exchanged).
Writes the instruction lists, the detectors of the verification as lists of record positions
(locations), and the candidate tables of corrections of weight <= 2 (masks of all words of weight
at most two with a given syndrome, resp. syndrome and parity).  Also reruns the exhaustive
postselected check of `post_design.py` on both circuits.  Usage:

    python3 post_lean.py OUT.lean
"""
import sys, random, collections, itertools
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from post_design import *

def build():
    c = Circ(); A = anc(c, '0', DESIGNS['XZ_X'], random.Random(0))
    assert A == list(range(17))
    return c

def dual(c):
    d = Circ(); d.nq = c.nq
    sw = {'P0': 'PP', 'PP': 'P0', 'MZ': 'MX', 'MX': 'MZ'}
    for o in c.ops:
        if o[0] == 'CX': d.add('CX', o[2], o[1])
        else: d.add(sw[o[0]], o[1])
    return d

def det_positions(c):
    dets, midx, ml = detectors(c)
    return [[ml[k] for k in range(len(ml)) if dd >> k & 1] for dd in dets], dets, midx

KIND = {'P0': '.prep0', 'PP': '.prepPlus', 'CX': '.cnot', 'MZ': '.measZ', 'MX': '.measX'}

def lean_ops(c):
    toks = []
    for o in c.ops:
        a = o[1]; b = o[2] if o[0] == 'CX' else o[1]
        toks.append(f"⟨{KIND[o[0]]}, {a}, {b}⟩")
    return toks

def wrap(toks, ind='    '):
    out = []; line = ind + '['
    for i, t in enumerate(toks):
        s = t + (', ' if i < len(toks) - 1 else ']')
        if len(line) + len(s) > 99:
            out.append(line.rstrip()); line = ind + ' '
        line += s
    out.append(line)
    return '\n'.join(out)

def check(c, swap):
    """postselected PPP/PCP on accepted sets of <= 2 faults (post_design.run on a circuit)"""
    dets, midx, ml = detectors(c)
    sf = single_faults(c, list(range(17)), dets, midx)
    bad = 0; by_d = collections.defaultdict(list)
    for loc, sigs in sf:
        for (d, x, z) in sigs:
            if swap: x, z = z, x
            if d == 0 and not (ppp(x, z, 1) and pcp(x, z)): bad += 1
            by_d[d].append((loc, x, z))
    for d, lst in by_d.items():
        for (l1, x1, z1), (l2, x2, z2) in itertools.combinations(lst, 2):
            if l1 != l2 and not (ppp(x1 ^ x2, z1 ^ z2, 2) and pcp(x1 ^ x2, z1 ^ z2)): bad += 1
    return bad

if __name__ == '__main__':
    c = build(); p = dual(c)
    dz, _, _ = det_positions(c); dp, _, _ = det_positions(p)
    print('ops', len(c.ops), 'dets', len(dz), len(dp), file=sys.stderr)
    print('bad zero', check(c, False), 'bad plus', check(p, True), file=sys.stderr)
    # candidate tables: index = syndrome bits (face f -> bit f); repC index += 256 * parity
    repD = [[] for _ in range(256)]; repC = [[] for _ in range(512)]
    for v in LOW:
        repD[syn(v)].append(v); repC[syn(v) + 256 * (pc(v) & 1)].append(v)
    def tbl(T):
        return wrap(['[' + ', '.join(map(str, l)) + ']' for l in T], '  ')
    out = []
    out.append('def zeroOps : List RawOp :=\n' + wrap(lean_ops(c), '  '))
    out.append('def plusOps : List RawOp :=\n' + wrap(lean_ops(p), '  '))
    for name, ds in (('zeroDets', dz), ('plusDets', dp)):
        out.append(f'def {name} : List (List ℕ) :=\n' +
                   wrap(['[' + ', '.join(map(str, d)) + ']' for d in ds], '  '))
    out.append('def repD : List (List ℕ) :=\n' + tbl(repD))
    out.append('def repC : List (List ℕ) :=\n' + tbl(repC))
    open(sys.argv[1], 'w').write('\n\n'.join(out) + '\n')
