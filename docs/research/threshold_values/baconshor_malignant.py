"""True malignant pairs of the library's Bacon-Shor CNOT exRec (FT/Tower/Codes/BaconShor/Tower.lean):
EC = two rounds of the 12 gauge checks (vertical pairs then horizontal pairs, 4 locations each:
prep, CNOT, CNOT, meas), tracked correction (round-0 syndrome trivial: nothing; else correct by
the round-1 syndrome), transversal CNOT, exRec = lead EC(A,B), CNOT, trail EC(A,B): 4*96+9 = 393.
Adversarial Pauli faults; a pair is malignant if some Paulis and some input make the decoded output
wrong, compared with the ideal decoder placed after the leading ECs (AGP's
exRec correctness), in the X picture (orientation o = rows, X errors, CNOT copies A->B) or in the Z picture
(orientation o = columns, Z errors, CNOT copies B->A)."""
from itertools import product

def cell(d, k, m): return (m, k) if d else (k, m)

CHECKS = [(r, d, k, m) for r in (0, 1) for d in (False, True) for k in (0, 1) for m in (0, 1, 2)]
EC_LOCS = [(c, i) for c in CHECKS for i in range(4)]          # 96, in program order

def line(o, pos):  # the line of direction o through pos
    return pos[1] if o else pos[0]

def ec_options(o, loc):
    return [tuple(e) for e in _ec_options(o, loc)]

def _ec_options(o, loc):
    """effective X-picture faults at an EC location, as lists of ('flip', pos) / ('out',)."""
    (r, d, k, m), i = loc
    p1, p2 = cell(d, k, m), cell(d, k + 1, m)
    if d == o:   # Z x Z check (syndrome check of this picture): ancilla |0>, CNOTs data->anc, Z meas
        if i == 0: return [[('out',)]]
        if i == 1: return [[('flip', p1)], [('out',)], [('flip', p1), ('out',)]]
        if i == 2: return [[('flip', p2)], [('out',)], [('flip', p2), ('out',)]]
        return [[('out',)]]
    else:        # X x X check: ancilla |+>, CNOTs anc->data, X meas: ancilla X spreads to data
        if i == 0: return []                      # X on |+> : no effect
        if i == 1: return [[('flip', p1)], [('flip', p2)], [('flip', p1), ('flip', p2)]]
        if i == 2: return [[('flip', p2)]]
        return []

def run_ec(o, w, faults):
    """w: 3-bit word of line parities (bit j = line j).  faults: {loc_index: effect list}.
    Returns the output word after the tracked correction."""
    v = {(a, b): 0 for a in range(3) for b in range(3)}
    for j in range(3):
        v[cell(o, j, 0)] = (w >> j) & 1
    outs = {}
    for idx, ((r, d, k, m), i) in enumerate(EC_LOCS):
        if d == o:
            p1, p2 = cell(d, k, m), cell(d, k + 1, m)
            key = (r, k, m)
            if i == 0: outs[key] = 0
            if i == 1: outs[key] ^= v[p1]
            if i == 2: outs[key] ^= v[p2]
        for eff in faults.get(idx, []):
            if eff[0] == 'flip': v[eff[1]] ^= 1
            else: outs[(r, k, m)] ^= 1
    s = [[outs[(r, kk, 0)] ^ outs[(r, kk, 1)] ^ outs[(r, kk, 2)] for kk in (0, 1)] for r in (0, 1)]
    word = sum(((v[cell(o, j, 0)] ^ v[cell(o, j, 1)] ^ v[cell(o, j, 2)]) << j) for j in range(3))
    if s[0] != [0, 0]:
        a, b = s[1]
        corr = [a and not b, a and b, (not a) and b]
        word ^= sum(int(corr[j]) << j for j in range(3))
    return word

maj = lambda w: int(bin(w).count('1') >= 2)

def ec_table(o):
    """out[(w, frozen faults)] for no fault, one fault, two faults in the same EC."""
    singles = [(i, e) for i, l in enumerate(EC_LOCS) for e in ec_options(o, l)]
    tab = {}
    for w in range(8):
        tab[(w, ())] = run_ec(o, w, {})
        for s in singles:
            tab[(w, (s,))] = run_ec(o, w, {s[0]: s[1]})
    return tab, singles

def count():
    pictures = []
    for o, a_to_b in ((False, True), (True, False)):
        tab, singles = ec_table(o)
        def ec(w, fl, o=o, tab=tab):
            key = (w, tuple(fl))
            if key not in tab:
                d = {}
                for i, e in fl: d[i] = d.get(i, []) + list(e)
                tab[key] = run_ec(o, w, d)
            return tab[key]
        gad = [(q, e) for q in range(9) for e in ((1, 0), (0, 1), (1, 1))]
        pictures.append((o, a_to_b, ec, singles, gad))
    # global locations: ('LA'|'LB'|'TA'|'TB', ec index) or ('G', qubit)
    glocs = [(b, i) for b in ('LA', 'LB', 'TA', 'TB') for i in range(96)] + [('G', q) for q in range(9)]
    def opts(pic, gl):
        o, a_to_b, ec, singles, gad = pic
        if gl[0] == 'G': return [e for q, e in gad if q == gl[1]]
        return [e for i, e in singles if i == gl[1]]
    def fails(pic, faults):
        o, a_to_b, ec, singles, gad = pic
        per = {b: [] for b in ('LA', 'LB', 'TA', 'TB')}; g = []
        for gl, e in faults:
            if gl[0] == 'G': g.append((gl[1], e))
            else: per[gl[0]].append((gl[1], e))
        for wa, wb in product(range(8), repeat=2):
            a = ec(wa, sorted(per['LA'], key=str)); b = ec(wb, sorted(per['LB'], key=str))
            ia, ib = maj(a), maj(b)   # AGP: the ideal decoder after the leading ECs
            if a_to_b: b ^= a
            else: a ^= b
            for q, (ea, eb) in g:
                ln = 1 << line(o, (q // 3, q % 3))
                if ea: a ^= ln
                if eb: b ^= ln
            a = ec(a, sorted(per['TA'], key=str)); b = ec(b, sorted(per['TB'], key=str))
            ideal = (ia, ia ^ ib) if a_to_b else (ia ^ ib, ib)
            if (maj(a), maj(b)) != ideal: return True
        return False
    for pic in pictures:   # sanity: no single fault is malignant
        for gl in glocs:
            for e in opts(pic, gl):
                assert not fails(pic, [(gl, e)]), (gl, e)
    n = len(glocs); mal = 0
    for i in range(n):
        for j in range(i + 1, n):
            bad = False
            for pic in pictures:
                for e1 in opts(pic, glocs[i]):
                    for e2 in opts(pic, glocs[j]):
                        if fails(pic, [(glocs[i], e1), (glocs[j], e2)]):
                            bad = True; break
                    if bad: break
                if bad: break
            mal += bad
    return n, mal

if __name__ == '__main__':
    n, mal = count()
    from math import comb
    print(f"locations {n}, pairs {comb(n, 2)}, malignant pairs {mal}, threshold 1/{mal} = {1/mal:.3e}")
