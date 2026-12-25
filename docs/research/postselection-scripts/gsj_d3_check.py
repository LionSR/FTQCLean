"""Exact single-fault enumeration for the d=3 double check of Gidney-Shutty-Jones
(make_chunk_d3_double_cat_check, arXiv:2409.17595), with T gates (and with the S proxy).

Qubits 0..12. Data: 0,3,5,7,8,10,11. Partners: 1,2,4,6,9,12.
"""
import itertools, sys
import numpy as np

N = 13
DATA = [0, 3, 5, 7, 8, 10, 11]
PARTNERS = [1, 2, 4, 6, 9, 12]
PLAQ = [[8, 11, 10, 5], [7, 10, 5, 3], [3, 5, 8, 0]]

I2 = np.eye(2, dtype=complex)
X = np.array([[0, 1], [1, 0]], dtype=complex)
Y = np.array([[0, -1j], [1j, 0]], dtype=complex)
Z = np.array([[1, 0], [0, -1]], dtype=complex)
PAULI = {'I': I2, 'X': X, 'Y': Y, 'Z': Z}


def apply1(psi, U, q):
    psi = psi.reshape([2] * N)
    psi = np.moveaxis(np.tensordot(U, psi, axes=([1], [q])), 0, q)
    return psi.reshape(-1)


def apply_cx(psi, c, t):
    psi = psi.reshape([2] * N).copy()
    idx1 = [slice(None)] * N
    idx1[c] = 1
    sub = psi[tuple(idx1)]
    tt = t if t < c else t - 1
    sub = np.flip(sub, axis=tt)
    psi[tuple(idx1)] = sub
    return psi.reshape(-1)


def project_x(psi, q, outcome=+1):
    """Project qubit q onto |+> (outcome +1) and leave it there."""
    H = np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2)
    psi = apply1(psi, H, q).reshape([2] * N)
    idx = [slice(None)] * N
    idx[q] = 1 if outcome == +1 else 0
    psi[tuple(idx)] = 0
    return apply1(psi.reshape(-1), H, q)


def reset_plus(psi, q):
    """Measured in X with outcome +1 already, so the qubit is |+>: nothing to do."""
    return psi


def circuit(G):
    Gd = G.conj().T
    L = []
    L.append([('G', Gd, q) for q in DATA])
    L.append([('CX', 1, 0), ('CX', 9, 8), ('CX', 6, 7), ('CX', 4, 5), ('CX', 2, 3), ('CX', 12, 11)])
    L.append([('CX', 3, 1), ('CX', 5, 6), ('CX', 9, 12)])
    L.append([('CX', 5, 3), ('CX', 9, 10)])
    L.append([('CX', 5, 9)])
    L.append([('MX', 5)])
    L.append([('RX', 5)])
    L.append([('CX', 5, 9)])
    L.append([('CX', 5, 3), ('CX', 9, 10)])
    L.append([('CX', 3, 1), ('CX', 5, 6), ('CX', 9, 12)])
    L.append([('CX', 1, 0), ('CX', 9, 8), ('CX', 6, 7), ('CX', 12, 11), ('CX', 4, 5), ('CX', 2, 3)])
    L.append([('G', G, q) for q in DATA])
    L.append([('MX', q) for q in PARTNERS])
    return L


def run(L, psi, faults):
    """faults: dict layer_index -> list of (op_matrix_dict {qubit: 2x2}) applied after the layer."""
    for k, layer in enumerate(L):
        for g in layer:
            if g[0] == 'G':
                psi = apply1(psi, g[1], g[2])
            elif g[0] == 'CX':
                psi = apply_cx(psi, g[1], g[2])
            elif g[0] == 'MX':
                psi = project_x(psi, g[1], +1)
            elif g[0] == 'RX':
                pass  # postselected +1: already |+>
        for f in faults.get(k, []):
            for q, U in f.items():
                psi = apply1(psi, U, q)
    return psi


def basis_index(bits):
    i = 0
    for q in range(N):
        i |= (bits.get(q, 0)) << (N - 1 - q)
    return i


def code_states():
    # Z-stabilizers and X-stabilizers on the plaquettes; |0L> = sum over X-stabilizer group.
    gens = []
    for p in PLAQ:
        v = np.zeros(7, dtype=int)
        for q in p:
            v[DATA.index(q)] = 1
        gens.append(v)
    group = set()
    for coeffs in itertools.product([0, 1], repeat=3):
        v = sum(c * g for c, g in zip(coeffs, gens)) % 2
        group.add(tuple(v))
    def state(shift):
        psi = np.zeros(2 ** N, dtype=complex)
        for v in group:
            w = (np.array(v) + shift) % 2
            bits = {DATA[i]: int(w[i]) for i in range(7)}
            for p in PARTNERS:
                bits[p] = 0
            psi[basis_index(bits)] += 1
        return psi / np.linalg.norm(psi)
    z0 = state(np.zeros(7, dtype=int))
    z1 = state(np.ones(7, dtype=int))
    return z0, z1, gens


def plus_partners(psi):
    H = np.array([[1, 1], [1, -1]], dtype=complex) / np.sqrt(2)
    for p in PARTNERS:
        psi = apply1(psi, H, p)
    return psi


def main():
    T = np.diag([1, np.exp(1j * np.pi / 4)])
    S = np.diag([1, 1j])
    z0, z1, gens = code_states()
    results = {}
    for name, G in [('T', T), ('S', S)]:
        # check operator K = (G X G^dag)^{⊗7}; magic state = +1 eigvec of K in the code
        k1 = G @ X @ G.conj().T
        def applyK(psi):
            for q in DATA:
                psi = apply1(psi, k1, q)
            return psi
        B = np.stack([z0, z1], axis=1)
        Kc = B.conj().T @ np.stack([applyK(z0), applyK(z1)], axis=1)
        w, v = np.linalg.eig(Kc)
        j = int(np.argmin(abs(w - 1)))
        assert abs(w[j] - 1) < 1e-9, (name, w)
        m = B @ v[:, j]
        m = m / np.linalg.norm(m)
        psi0 = plus_partners(m)
        L = circuit(G)
        ideal = run(L, psi0, {})
        acc = np.linalg.norm(ideal)
        # ideal output must be m (partners |+>) with amplitude 1
        ov = np.vdot(psi0, ideal)
        print(name, 'ideal acceptance amplitude', acc, 'overlap with input', ov)
        # syndromes and junk weight of the 7-qubit Steane code
        Hm = np.array(gens)  # 3x7
        def syn(vec):
            return tuple(Hm @ vec % 2)
        col = {syn(np.eye(7, dtype=int)[i]): i for i in range(7)}
        # projector-based analysis of an output state psi (partners already |+>)
        def analyse(psi):
            # remove partners: they are |+>; contract them
            psi = psi.reshape([2] * N)
            plus = np.array([1, 1]) / np.sqrt(2)
            for p in sorted(PARTNERS, reverse=True):
                psi = np.tensordot(psi, plus.conj(), axes=([p], [0]))
            data = psi.reshape(-1)  # order of remaining axes: DATA in increasing order = DATA list
            out = []
            # decompose by syndrome: (sx, sz). Apply correction dec(s)^dag, project to code.
            for sx in itertools.product([0, 1], repeat=3):
                for sz in itertools.product([0, 1], repeat=3):
                    ops = {}
                    if any(sx):
                        ops.setdefault(col[sx], I2)
                        ops[col[sx]] = X @ ops[col[sx]]
                    if any(sz):
                        ops.setdefault(col[sz], I2)
                        ops[col[sz]] = Z @ ops[col[sz]]
                    jw = len(ops)
                    # code projector after undoing dec: <code| dec^dag data
                    d = data.reshape([2] * 7)
                    for i, U in ops.items():
                        d = np.moveaxis(np.tensordot(U.conj().T, d, axes=([1], [i])), 0, i)
                    d = d.reshape(-1)
                    # code states restricted to data axes
                    def restrict(c):
                        c = c.reshape([2] * N)
                        idx = [slice(None)] * N
                        for p in PARTNERS:
                            idx[p] = 0
                        return c[tuple(idx)].reshape(-1)
                    c0, c1 = restrict(z0), restrict(z1)
                    mm = restrict(m)
                    a0, a1 = np.vdot(c0, d), np.vdot(c1, d)
                    comp = a0 * c0 + a1 * c1
                    good = np.vdot(mm, comp)
                    wrong = np.linalg.norm(comp - good * mm)
                    out.append((sx, sz, jw, abs(good), wrong))
            return out
        base = analyse(ideal)
        # enumerate single faults
        locs = []
        for k, layer in enumerate(L):
            qs = set()
            for g in layer:
                if g[0] == 'CX':
                    qs |= {g[1], g[2]}
                else:
                    qs.add(g[2] if g[0] == 'G' else g[1])
            for q in range(N):  # every qubit after every layer (covers idles)
                if any(g[0] == 'MX' and g[1] == q for g in layer):
                    continue  # the qubit was just measured: it is reset or discarded
                for P in 'XYZ':
                    locs.append((k, {q: PAULI[P]}, f'L{k} {P}{q}'))
            for g in layer:
                if g[0] == 'CX':
                    for P1, P2 in itertools.product('IXYZ', repeat=2):
                        if P1 != 'I' and P2 != 'I':
                            locs.append((k, {g[1]: PAULI[P1], g[2]: PAULI[P2]},
                                         f'L{k} {P1}{g[1]}{P2}{g[2]}'))
        viol = []
        for k, f, label in locs:
            out = run(L, psi0, {k: [f]})
            for sx, sz, jw, good, wrong in analyse(out):
                if wrong > 1e-9 and jw <= 1:
                    viol.append((label, sx, sz, jw, wrong))
        print(name, 'single faults checked:', len(locs))
        print(name, 'violations (wrong logical in a sector of junk weight <= 1):', len(viol))
        for v_ in viol[:40]:
            print('  ', v_)
        results[name] = viol
    return results


if __name__ == '__main__':
    main()
