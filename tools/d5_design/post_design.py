"""Postselected verified preparations of |0bar> for the [[17,1,5]] color code.

With rejection (Gottesman Section 13.1, AGP Section 7) an attempt is accepted iff every detector
of its verification is trivial.  The postselected PPP and PCP at t = 2 (FTQCLean
`PauliFrame.PrepGadget.IsPPPPost`, `IsPCPPost`) ask: for every set of at most two faults whose
detector bits vanish, the output passes the s-filter (s = number of faults; modulo the
normalizer C^perp in both components, weight of the union of supports) and decodes within two
errors to |0bar> (X part modulo C, Z part modulo C^perp).

Only accepted fault sets are tested, so pairs of faults are grouped by their detector bits and
only pairs with equal bits are combined.  Usage:

    python3 post_design.py NAME SEED     # NAME in DESIGNS below
"""
import random, sys, collections, itertools
from sim import *
from design import anc, L, ZERO, NEG, FIXED

X1 = (None, [('X', L)])
DESIGNS = {
    'unverified': L,
    'X': X1,
    'XZ': NEG['XZ'],
    'XXZZ': NEG['XXZZ'],
    'XZ_X': (None, [('X', L), ('Z', X1)]),
    'XXZ_X': (None, [('X', L), ('X', L), ('Z', X1)]),
    'XXZZ_X': NEG['X2Z2pre1'],
    'ZERO': ZERO,
}

LOW = [0] + [1 << i for i in range(n)] + [(1 << i) | (1 << j) for i in range(n)
                                          for j in range(i + 1, n)]

def reps(red):
    """coset -> list of vectors of weight <= 2 in that coset"""
    d = collections.defaultdict(list)
    for v in LOW: d[red(v)].append(v)
    return d

REPS_C, REPS_D = reps(redC), reps(redD)

def joint_ok(x, z, s, rx, rz, redx, redz):
    """exists fx in x + code_x, fz in z + code_z with |supp fx ∪ supp fz| <= s"""
    for a in rx.get(redx(x), []):
        if pc(a) > s: continue
        for b in rz.get(redz(z), []):
            if pc(a | b) <= s: return True
    return False

def ppp(x, z, s): return joint_ok(x, z, s, REPS_D, REPS_D, redD, redD)
def pcp(x, z): return joint_ok(x, z, 2, REPS_C, REPS_D, redC, redD)

def run(name, seed):
    rng = random.Random(seed)
    c = Circ(); A = anc(c, '0', DESIGNS[name], rng)
    dets, midx, ml = detectors(c)
    sf = single_faults(c, A, dets, midx)
    bad = 0; checked = 0
    by_d = collections.defaultdict(list)
    for loc, sigs in sf:
        for (d, x, z) in sigs:
            if d == 0:
                checked += 1
                if not (ppp(x, z, 1) and pcp(x, z)): bad += 1
            by_d[d].append((loc, x, z))
    for d, lst in by_d.items():
        # two faults are accepted together iff their detector bits are equal
        for (l1, x1, z1), (l2, x2, z2) in itertools.combinations(lst, 2):
            if l1 == l2: continue
            checked += 1
            if not (ppp(x1 ^ x2, z1 ^ z2, 2) and pcp(x1 ^ x2, z1 ^ z2)): bad += 1
    nsig = sum(len(s) for _, s in sf)
    print(name, 'seed', seed, 'q', c.nq, 'ops', len(c.ops), 'dets', len(dets),
          'singles', nsig, 'accepted sets checked', checked, 'bad', bad, flush=True)
    return bad, checked

if __name__ == '__main__':
    run(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 0)
