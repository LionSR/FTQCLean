"""Malignant Pauli pairs of a Steane CNOT exRec, sorted by syndrome-record class.

Simplified model (stated in agp_syndrome_classes.md):
- blocks A, B of the Steane code; exRec = lead EC(A), lead EC(B), transversal CNOT A->B,
  trail EC(A), trail EC(B);
- Steane EC, once per type: X-part (|0bar> ancilla, ideal prep, CNOT data->anc, Z-measure),
  then Z-part (|+bar> ancilla, ideal prep, CNOT anc->data, X-measure), Pauli-frame correction;
- fault locations: every data/ancilla CNOT (15 Paulis after the gate), every ancilla
  measurement (1 Pauli: outcome flip), every gadget CNOT (15 Paulis); no storage faults;
- input: a codeword with no error.  A pair is malignant if the ideal decoder after the exRec
  sees a logical error on A or B.
- class of a pair = shift of the 8 recorded 3-bit syndromes (4 ECs x {X, Z}).
"""
from itertools import combinations
from collections import Counter
import math

def synd(v):
    s = 0
    for i in range(7):
        if v >> i & 1: s ^= i + 1
    return s
def corr(v):  # apply the Hamming correction
    s = synd(v)
    return v ^ (1 << (s - 1)) if s else v
def logical(v):  # residual after ideal decoding is a codeword; odd weight = logical
    return bin(corr(v)).count('1') & 1

PAULI2 = [(a, b) for a in range(4) for b in range(4) if (a, b) != (0, 0)]  # 0=I,1=X,2=Z,3=Y
xs = lambda p: p & 1        # X component
zs = lambda p: p >> 1 & 1   # Z component

# locations: (ec_index or 'G', part 'X'/'Z'/'G', kind 'cnot'/'meas', qubit i)
ECS = ['LA', 'LB', 'TA', 'TB']
locs = []
for ec in ECS:
    for part in 'XZ':
        for i in range(7):
            locs.append((ec, part, 'cnot', i))
            locs.append((ec, part, 'meas', i))
for i in range(7):
    locs.append(('G', 'G', 'cnot', i))
def options(l):
    return PAULI2 if l[2] == 'cnot' else [None]

def run_ec(ex, ez, faults, ec):
    """faults: dict (part,kind,i) -> pauli; returns (ex, ez, sX, sZ)."""
    rawX = ex; dx = 0; dz = 0
    for (part, kind, i), p in faults.items():
        if part == 'X':
            if kind == 'cnot':
                pd, pa = p
                rawX ^= xs(pa) << i          # X on ancilla flips the Z outcome
                dx ^= xs(pd) << i; dz ^= zs(pd) << i
            else:
                rawX ^= 1 << i
    ex ^= dx; ez ^= dz
    rawZ = ez; dx = 0; dz = 0
    for (part, kind, i), p in faults.items():
        if part == 'Z':
            if kind == 'cnot':
                pa, pd = p                   # control = ancilla, target = data
                rawZ ^= zs(pa) << i          # Z on ancilla flips the X outcome
                dx ^= xs(pd) << i; dz ^= zs(pd) << i
            else:
                rawZ ^= 1 << i
    ex ^= dx; ez ^= dz
    sX, sZ = synd(rawX), synd(rawZ)
    if sX: ex ^= 1 << (sX - 1)
    if sZ: ez ^= 1 << (sZ - 1)
    return ex, ez, sX, sZ

def run(fault_list):
    per = {ec: {} for ec in ECS}; gad = {}
    for l, p in fault_list:
        if l[0] == 'G': gad[l[3]] = p
        else: per[l[0]][(l[1], l[2], l[3])] = p
    rec = []
    exA, ezA, a, b = run_ec(0, 0, per['LA'], 'LA'); rec += [a, b]
    exB, ezB, a, b = run_ec(0, 0, per['LB'], 'LB'); rec += [a, b]
    exB ^= exA; ezA ^= ezB                      # transversal CNOT A -> B
    for i, (pA, pB) in gad.items():
        exA ^= xs(pA) << i; ezA ^= zs(pA) << i
        exB ^= xs(pB) << i; ezB ^= zs(pB) << i
    exA, ezA, a, b = run_ec(exA, ezA, per['TA'], 'TA'); rec += [a, b]
    exB, ezB, a, b = run_ec(exB, ezB, per['TB'], 'TB'); rec += [a, b]
    fail = logical(exA) or logical(ezA) or logical(exB) or logical(ezB)
    return fail, tuple(rec)

if __name__ == '__main__':
    single = [(l, p) for l in locs for p in options(l)]
    # sanity: no single fault is malignant
    assert not any(run([f])[0] for f in single), "a single fault fails"
    nloc = len(locs)
    tot = 0; lead = 0; cls_all = Counter(); cls_rest = Counter(); locpairs = set()
    for i in range(nloc):
        for j in range(i + 1, nloc):
            li, lj = locs[i], locs[j]
            for p in options(li):
                for q in options(lj):
                    fail, rec = run([(li, p), (lj, q)])
                    if not fail: continue
                    tot += 1; locpairs.add((i, j)); cls_all[rec] += 1
                    if li[0] in ('LA', 'LB') or lj[0] in ('LA', 'LB'):
                        lead += 1
                    else:
                        cls_rest[rec[4:]] += 1
    rest = tot - lead
    q_all = math.sqrt(sum(m * m for m in cls_all.values()))
    q_rest = math.sqrt(sum(m * m for m in cls_rest.values()))
    print(f"locations {nloc}, single Pauli faults {len(single)}")
    print(f"malignant location pairs {len(locpairs)}, malignant Pauli pairs T = {tot}")
    print(f"B_lead = {lead} ({lead/tot:.1%}), rest = {rest}")
    print(f"rest: classes {len(cls_rest)}, M0 (zero trailing shift) = {cls_rest[(0,0,0,0)]}, "
          f"max M_c = {max(cls_rest.values())}, sqrt(sum M_c^2) = {q_rest:.1f}")
    print(f"all pairs, all records (the invalid eq. (80) form): classes {len(cls_all)}, "
          f"max {max(cls_all.values())}, sqrt(sum M_c^2) = {q_all:.1f}")
    print(f"gain of the valid form over the triangle bound T: T/(B_lead+sqrt) = "
          f"{tot/(lead+q_rest):.2f}")
    print(f"gain of the invalid form: T/sqrt(sum) = {tot/q_all:.2f}")
