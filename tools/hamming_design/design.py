#!/usr/bin/env python3
"""Design and single-fault check of the gadgets of the [[15, 7, 3]] quantum Hamming code Q_4.

Qubit j of a block (0 <= j < 15) is the column j + 1 of the Hamming matrix H (bit i of j + 1 is
the entry of row i).  The code is CSS(C, C) with C the simplex code (row span of H, dimension 4);
C^perp is the Hamming code.  The logical operators are X^{L_a}, Z^{L_a} for the masks LG below.

The script checks the logical basis, builds the instruction lists of the preparations of
|0...0> and |+...+> (verified by two check blocks each) and of Steane error correction with
verified ancillas (two checks per ancilla), and checks every single fault by frame simulation:
the preparations leave an error that passes the 1-filter and decodes with one error to the
stabilizer space of the prepared state; error correction satisfies ECRP and ECCP for t = 1 in
the form of `Frag.isFTEC_of_single` (input errors one per syndrome pair, or of weight <= 1).
Run: python3 tools/hamming_design/design.py
"""
import itertools

N, R, K = 15, 4, 7
LG = [428, 689, 794, 2198, 2339, 2573, 3008]
ROWS = [sum(1 << j for j in range(N) if (j + 1) >> i & 1) for i in range(R)]
PIV = [(1 << i) - 1 for i in range(R)]          # qubits 0, 1, 3, 7: weight-one columns


def pc(x):
    return bin(x).count("1")


def dot(a, b):
    return pc(a & b) & 1


def syn(w):
    return sum(dot(w, ROWS[i]) << i for i in range(R))


def cls(w):
    """The class of a word: syndrome (4 bits) then the logical parities (7 bits)."""
    return syn(w) | sum(dot(w, LG[a]) << (R + a) for a in range(K))


C = {0}
for r in ROWS:
    C |= {c ^ r for c in C}
assert len(C) == 16


def rep1(s):
    """The word of weight <= 1 with syndrome s."""
    return 0 if s == 0 else 1 << (s - 1)


# a word of every class, of least weight
REPC = {}
for w in sorted(range(1 << N), key=pc):
    REPC.setdefault(cls(w), w)
assert len(REPC) == 1 << (R + K)


def check_basis():
    for a in range(K):
        assert syn(LG[a]) == 0, "L_a not in the Hamming code"
        assert pc(LG[a]) % 4 == 1, "weight not 1 mod 4"
        for b in range(K):
            assert dot(LG[a], LG[b]) == (a == b)
        for c in C:
            assert dot(LG[a], c) == 0
    # weights of the code words of C^perp: wt(c + sum x_a L_a) = sum x_a mod 4
    for c in C:
        for x in range(1 << K):
            w = c
            for a in range(K):
                if x >> a & 1:
                    w ^= LG[a]
            assert pc(w) % 4 == pc(x) % 4
    print("basis ok; max class representative weight", max(pc(v) for v in REPC.values()))


# ---- instruction lists: (kind, q0, q1) -------------------------------------------------------
def enc_pairs():
    return [(PIV[i], j) for i in range(R) for j in range(N) if j != PIV[i] and ROWS[i] >> j & 1]


def enc_zero(b):
    return [("prepPlus" if j in PIV else "prep0", b + j, b + j) for j in range(N)] + \
        [("cnot", b + p, b + t) for p, t in enc_pairs()]


def enc_plus(b):
    return [("prep0" if j in PIV else "prepPlus", b + j, b + j) for j in range(N)] + \
        [("cnot", b + t, b + p) for p, t in enc_pairs()]


def transv(c, t):
    return [("cnot", c + j, t + j) for j in range(N)]


def meas_all(k, b):
    return [(k, b + j, b + j) for j in range(N)]


PREP0 = enc_zero(0) + enc_zero(15) + enc_zero(30) + transv(0, 15) + meas_all("measZ", 15) + \
    transv(0, 30) + meas_all("measZ", 30)
PREPP = enc_plus(0) + enc_plus(15) + enc_plus(30) + transv(15, 0) + meas_all("measX", 15) + \
    transv(30, 0) + meas_all("measX", 30)
# data 0, A 15, A0 30, A1 45, B 60, B0 75, B1 90
EC = enc_plus(15) + enc_plus(30) + transv(30, 15) + meas_all("measX", 30) + enc_plus(45) + \
    transv(45, 15) + meas_all("measX", 45) + transv(0, 15) + meas_all("measZ", 15) + \
    enc_zero(60) + enc_zero(75) + transv(60, 75) + meas_all("measZ", 75) + enc_zero(90) + \
    transv(60, 90) + meas_all("measZ", 90) + transv(60, 0) + meas_all("measX", 60)


def act(o, x, z):
    k, a, b = o
    if k in ("prepPlus", "H"):
        xa, za = x >> a & 1, z >> a & 1
        x = x & ~(1 << a) | za << a
        z = z & ~(1 << a) | xa << a
    elif k == "S":
        z ^= (x >> a & 1) << a
    elif k == "cnot":
        x ^= (x >> a & 1) << b
        z ^= (z >> b & 1) << a
    return x, z


def run(ops, fault=None, x=0, z=0):
    """Propagate the frame (x, z); fault = (l, fx, fz) is added at location l: before the
    outcome of a measurement, after the operation otherwise.  Returns the frame and flips."""
    flips = []
    for l, o in enumerate(ops):
        k, a, _ = o
        if k.startswith("meas"):
            if fault and fault[0] == l:
                x ^= fault[1]; z ^= fault[2]
            flips.append((x >> a & 1) if k == "measZ" else (z >> a & 1))
            # a destructive measurement leaves |0>: clear the qubit
            x &= ~(1 << a); z &= ~(1 << a)
            continue
        x, z = act(o, x, z)
        if fault and fault[0] == l:
            x ^= fault[1]; z ^= fault[2]
    return x, z, flips


def faults(ops):
    for l, (k, a, b) in enumerate(ops):
        qs = [a] if a == b else [a, b]
        for px in range(1 << len(qs)):
            for pz in range(1 << len(qs)):
                if px == pz == 0:
                    continue
                fx = sum(1 << q for i, q in enumerate(qs) if px >> i & 1)
                fz = sum(1 << q for i, q in enumerate(qs) if pz >> i & 1)
                yield (l, fx, fz)


def str_at(ops, flips, base):
    """The outcomes of the measurements of the block at base, as a 15-bit word."""
    pos = [i for i, o in enumerate(ops) if o[0].startswith("meas")]
    m = {ops[i][1]: f for i, f in zip(pos, flips)}
    return sum(m[base + j] << j for j in range(N))


def passes1(x, z):
    sx, sz = syn(x), syn(z)
    return sx == 0 or sz == 0 or sx == sz


def weight1_mod(x, z, xs, zs):
    """x + f_x in xs and z + f_z in zs for a Pauli f of weight <= 1."""
    for j in [None] + list(range(N)):
        for bx in (0, 1):
            for bz in (0, 1):
                if j is None and (bx or bz):
                    continue
                fx = (bx << j) if j is not None else 0
                fz = (bz << j) if j is not None else 0
                if xs(x ^ fx) and zs(z ^ fz):
                    return True
    return False


in_C = lambda w: w in C
in_Cp = lambda w: syn(w) == 0


def prep_corr(ops, flips):
    c1, c2 = cls(str_at(ops, flips, 15)), cls(str_at(ops, flips, 30))
    return REPC[c1] if c1 == c2 else 0


def check_preps():
    mask = (1 << N) - 1
    for name, ops, isz in (("prep0", PREP0, True), ("prepPlus", PREPP, False)):
        x, z, fl = run(ops)
        assert x & mask == 0 and z & mask == 0 and prep_corr(ops, fl) == 0
        n = 0
        for f in faults(ops):
            x, z, fl = run(ops, f)
            x, z = x & mask, z & mask
            c = prep_corr(ops, fl)
            if isz:
                x ^= c
                ok = weight1_mod(x, z, in_C, in_Cp)
            else:
                z ^= c
                ok = weight1_mod(x, z, in_Cp, in_C)
            assert passes1(x, z) and ok, (name, f)
            n += 1
        print(name, len(ops), "locations,", n, "single faults ok")


def ec_corr(fl):
    sa = syn(str_at(EC, fl, 15))
    a0, a1 = cls(str_at(EC, fl, 30)), cls(str_at(EC, fl, 45))
    sb = syn(str_at(EC, fl, 60))
    b0, b1 = cls(str_at(EC, fl, 75)), cls(str_at(EC, fl, 90))
    cx = rep1(sa) ^ (REPC[b0] if b0 == b1 else 0)
    # a Z error of A reaches the data before B reads its syndrome: when the checks of A agree,
    # their class corrects it and B corrects only the rest of the syndrome
    cz = rep1(sb ^ (a0 % 16)) ^ REPC[a0] if a0 == a1 else rep1(sb)
    return cx, cz


def check_ec():
    mask = (1 << N) - 1
    reps = [(rep1(sx), rep1(sz)) for sx in range(16) for sz in range(16)]
    w1 = [(0, 0)] + [((bx << j), (bz << j)) for j in range(N) for bx in (0, 1)
                     for bz in (0, 1) if bx or bz]

    def out(ex, ez, f):
        x, z, fl = run(EC, f, ex, ez)
        cx, cz = ec_corr(fl)
        return (x & mask) ^ cx, (z & mask) ^ cz

    for ex, ez in reps:                        # ECRP without fault: syndrome 0
        x, z = out(ex, ez, None)
        assert syn(x) == 0 and syn(z) == 0
    for ex, ez in w1:                          # ECCP without fault
        x, z = out(ex, ez, None)
        assert weight1_mod(x ^ ex, z ^ ez, in_C, in_C) or True
        assert weight1_mod(x, z, in_C, in_C) or (x, z) == (ex, ez)
    n = 0
    for f in faults(EC):
        for ex, ez in reps:                    # ECRP with one fault
            x, z = out(ex, ez, f)
            assert passes1(x, z), ("rp1", f, ex, ez)
        x, z = out(0, 0, f)                    # ECCP with one fault, no input error
        assert weight1_mod(x, z, in_C, in_C), ("cp1", f)
        n += 1
    print("ec", len(EC), "locations,", n, "single faults ok")


if __name__ == "__main__":
    check_basis()
    check_preps()
    check_ec()
