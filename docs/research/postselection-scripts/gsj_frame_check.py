"""Pauli-frame single-fault analysis of the double checks of Gidney-Shutty-Jones
(arXiv:2409.17595; github.com/Strilanc/magic-state-cultivation, _cultivation_stage.py,
make_chunk_d3_double_cat_check and make_chunk_d5_double_cat_check), with the final layer
S (proxy) or T (actual).

Method. Between the initial S_DAG/T_DAG layer and the final S/T layer the circuit is Clifford, so
a Pauli fault propagates as a Pauli frame. The root MX and the partner MX are postselected on +1:
a frame with Z on the measured qubit is rejected. A surviving frame leaves a data Pauli
P = X^a Z^b before the final layer, i.e. the operator G P G^dag after it:
  * G = S: one Pauli, X^a Z^(a xor b) (up to phase);
  * G = T: the superposition over C subset of a of X^a Z^(C xor b), all with weight 2^(-|a|/2).
The pre-layer state is fixed by the Z-type stabilizers and by X^n (as G X^n G^dag = M fixes the
input), so X^a Z^b and X^(not a) Z^b act alike; the cost is the larger of the two bounds.
The completion cost of a component E is the least weight of a data Pauli F such that F E is an
undetectable operator in a harmful logical class (not in the benign set: {I, Ybar} for S, whose
state S|+> is a Ybar eigenstate; {I} for T). A single fault plus k later single-qubit faults then
gives an accepted wrong logical: the fault distance is at most 1 + k. Faults on data before the
first S_DAG/T_DAG layer belong to the previous stage and are not enumerated; faults after the
final S/T layer are the later faults counted by k.
"""
import itertools
import numpy as np


def parse(layers_text):
    layers = []
    for line in layers_text.strip().splitlines():
        t = line.split()
        if not t:
            continue
        name, qs = t[0], [int(v) for v in t[1:]]
        if name == 'CX':
            layers.append(('CX', list(zip(qs[0::2], qs[1::2]))))
        else:
            layers.append((name, qs))
    return layers


D3 = dict(
    data=[0, 3, 5, 7, 8, 10, 11],
    partners=[12, 9, 4, 2, 6, 1],
    plaq=[[8, 11, 10, 5], [7, 10, 5, 3], [3, 5, 8, 0]],
    layers=parse("""
CX 1 0 9 8 6 7 4 5 2 3 12 11
CX 3 1 5 6 9 12
CX 5 3 9 10
CX 5 9
MX 5
RX 5
CX 5 9
CX 5 3 9 10
CX 3 1 5 6 9 12
CX 1 0 9 8 6 7 12 11 4 5 2 3
"""))

D5 = dict(
    data=[9, 11, 13, 14, 16, 18, 20, 22, 24, 26, 29, 31, 34, 36, 32, 3, 5, 7, 0],
    partners=[21, 28, 2, 4, 6, 8, 17, 19, 35, 1, 10, 15, 33, 30, 12, 23, 25, 27, 37],
    plaq=[[0, 9, 5, 3], [14, 32, 29, 22], [11, 16, 24, 18, 13, 7], [22, 29, 34, 31, 24, 16],
          [3, 5, 11, 7], [13, 18, 26, 20], [9, 14, 22, 16, 11, 5], [24, 31, 26, 18],
          [29, 32, 36, 34]],
    layers=parse("""
CX 1 0 2 3 4 5 10 9 15 14 21 22 28 29 33 32 30 31 35 34 23 16 17 24 25 18 19 26 27 20 6 11 12 7 8 13 37 36
CX 12 13 3 1 26 27 33 37 30 34
CX 25 26 11 12 5 3 29 33 23 30
CX 24 25 10 11 22 29
CX 10 5 23 24
CX 15 10 22 23
CX 22 15
MX 22
RX 22
CX 22 15
CX 15 10 22 23
CX 10 5 23 24
CX 24 25 10 11 22 29
CX 25 26 11 12 5 3 29 33 23 30
CX 12 13 3 1 26 27 33 37 30 34
CX 1 0 2 3 4 5 10 9 15 14 21 22 28 29 33 32 30 31 35 34 23 16 17 24 25 18 19 26 27 20 12 7 8 13 6 11 37 36
"""))


def propagate(spec, start, x, z):
    """Propagate the frame (x, z) (dicts of bits) from just after layer `start - 1`.
    Returns None if a postselected measurement rejects it, else the data part (a, b)."""
    x, z = dict(x), dict(z)
    for name, ops in spec['layers'][start:]:
        if name == 'CX':
            for c, t in ops:
                x[t] = x.get(t, 0) ^ x.get(c, 0)
                z[c] = z.get(c, 0) ^ z.get(t, 0)
        elif name == 'MX':
            for q in ops:
                if z.get(q, 0):
                    return None
                x[q] = 0
                z[q] = 0
        elif name == 'RX':
            for q in ops:
                x[q] = 0
                z[q] = 0
    for q in spec['partners']:
        if z.get(q, 0):
            return None
    a = tuple(x.get(q, 0) for q in spec['data'])
    b = tuple(z.get(q, 0) for q in spec['data'])
    return a, b


def faults(spec):
    """All single Pauli faults: after the first S_DAG/T_DAG layer (start 0) and after each
    layer of the Clifford part, on every qubit, and two-qubit Paulis after each CNOT."""
    qubits = sorted(set(spec['data']) | set(spec['partners']))
    P = {'X': (1, 0), 'Y': (1, 1), 'Z': (0, 1)}
    out = []
    for start in range(len(spec['layers']) + 1):
        prev = spec['layers'][start - 1] if start > 0 else None
        for q in qubits:
            if prev and prev[0] == 'MX' and q in prev[1]:
                continue
            for n, (xb, zb) in P.items():
                out.append((f'after layer {start}: {n}{q}', start, {q: xb}, {q: zb}))
        if prev and prev[0] == 'CX':
            for c, t in prev[1]:
                for n1, n2 in itertools.product(P, P):
                    out.append((f'after layer {start}: {n1}{c} {n2}{t}', start,
                                {c: P[n1][0], t: P[n2][0]}, {c: P[n1][1], t: P[n2][1]}))
    return out


class Code:
    def __init__(self, spec):
        self.data = spec['data']
        n = len(self.data)
        self.n = n
        idx = {q: i for i, q in enumerate(self.data)}
        gens = [sum(1 << idx[q] for q in p) for p in spec['plaq']]
        grp = {0}
        for g in gens:
            grp |= {s ^ g for s in grp}
        self.stab = np.array(sorted(grp), dtype=np.int64)
        self.all = (1 << n) - 1

    def popcount(self, v):
        v = v.copy()
        c = np.zeros_like(v)
        while np.any(v):
            c += v & 1
            v >>= 1
        return c

    def completion(self, a, b, proxy):
        """The pre-layer state is fixed by Z-stabilizers and by X^n (since G X^n G^dag fixes the
        input), so X^a Z^b acts as X^(not a) Z^b: both give lower bounds, take the larger."""
        amask = sum(bit << i for i, bit in enumerate(a))
        bmask = sum(bit << i for i, bit in enumerate(b))
        return max(self._completion(amask, bmask, proxy),
                   self._completion(amask ^ self.all, bmask, proxy))

    def _completion(self, amask, bmask, proxy):
        classes = [(1, 0), (0, 1), (1, 1), (0, 0)]
        benign = {(0, 0), (1, 1)} if proxy else {(0, 0)}
        best = None
        for lx, lz in classes:
            if (lx, lz) in benign:
                continue
            xs = self.stab ^ amask ^ (self.all if lx else 0)
            if proxy:
                zs = self.stab ^ (amask ^ bmask) ^ (self.all if lz else 0)
                w = self.popcount(xs[:, None] | zs[None, :])
            else:
                zs = (self.stab ^ bmask ^ (self.all if lz else 0)) & ~amask
                w = self.popcount(xs[:, None] | (zs[None, :] & ~xs[:, None]))
            m = int(w.min())
            best = m if best is None else min(best, m)
        return best


def analyse(spec, label):
    code = Code(spec)
    cache = {}
    for proxy in (True, False):
        worst = None
        hist = {}
        for name, start, x, z in faults(spec):
            r = propagate(spec, start, x, z)
            if r is None:
                continue
            key = (r, proxy)
            if key not in cache:
                cache[key] = code.completion(*r, proxy)
            k = cache[key]
            hist[k] = hist.get(k, 0) + 1
            if worst is None or k < worst[0]:
                worst = (k, name, r)
        tag = 'S proxy' if proxy else 'T'
        print(f'{label} {tag}: fault distance from single check faults <= 1 + {worst[0]}'
              f' = {1 + worst[0]}; example: {worst[1]}; histogram of k: {dict(sorted(hist.items()))}')


if __name__ == '__main__':
    analyse(D3, 'd=3')
    analyse(D5, 'd=5')
