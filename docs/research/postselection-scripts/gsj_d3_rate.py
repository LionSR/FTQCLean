"""Leading-order (p^2) accepted logical error of the d = 3 double check of Gidney-Shutty-Jones,
from faults inside the check and in a window of idle layers after it, under uniform
depolarizing noise, with real T gates and with the S proxy.

Noise (uniform depolarizing, strength p), at the locations of gsj_frame_check.D3:
  * after the first T^dag (S^dag) layer: DEPOLARIZE1(p) on data; Z with prob p on the partners
    (reset error of RX);
  * after each CNOT layer: DEPOLARIZE2(p) on each CNOT pair, DEPOLARIZE1(p) on idle qubits;
  * MX: outcome flip with prob p (Z before MX); RX of the root: Z with prob p;
  * after the final T (S) layer: DEPOLARIZE1(p) on data (the gate error);
  * W further idle layers on the data before the next stabilizer measurement: DEPOLARIZE1(p).
Flags and the root are postselected on +1 (outcome flips combine by XOR), and an ideal
stabilizer round then projects onto the code space. The event "accepted with a wrong logical"
has weight |(1 - |m><m|) Pi_code psi|^2 for the resulting state psi.
"""
import itertools
import numpy as np
import gsj_frame_check as g
import gsj_frame_verify as v

P1 = {'X': (1, 0), 'Y': (1, 1), 'Z': (0, 1)}


def propagate_full(spec, start, x, z):
    x, z = dict(x), dict(z)
    flips = []
    for name, ops in spec['layers'][start:]:
        if name == 'CX':
            for c, t in ops:
                x[t] = x.get(t, 0) ^ x.get(c, 0)
                z[c] = z.get(c, 0) ^ z.get(t, 0)
        elif name == 'MX':
            for q in ops:
                flips.append(z.get(q, 0))
                x[q] = 0
                z[q] = 0
        elif name == 'RX':
            for q in ops:
                x[q] = 0
                z[q] = 0
    for q in spec['partners']:
        flips.append(z.get(q, 0))
    a = tuple(x.get(q, 0) for q in spec['data'])
    b = tuple(z.get(q, 0) for q in spec['data'])
    return tuple(flips), a, b


def check_faults(spec, p):
    """(weight, flips, a, b) for the stochastic faults inside the check."""
    out = []
    data, partners = spec['data'], spec['partners']
    def add(w, start, x, z):
        out.append((w,) + propagate_full(spec, start, x, z))
    for q in data:
        for n, (xb, zb) in P1.items():
            add(p / 3, 0, {q: xb}, {q: zb})
    for q in partners:
        add(p, 0, {}, {q: 1})
    for k, (name, ops) in enumerate(spec['layers']):
        start = k + 1
        busy = set()
        if name == 'CX':
            for c, t in ops:
                busy |= {c, t}
                for n1, n2 in itertools.product(['I', 'X', 'Y', 'Z'], repeat=2):
                    if n1 == 'I' and n2 == 'I':
                        continue
                    xb = {c: P1.get(n1, (0, 0))[0], t: P1.get(n2, (0, 0))[0]}
                    zb = {c: P1.get(n1, (0, 0))[1], t: P1.get(n2, (0, 0))[1]}
                    add(p / 15, start, xb, zb)
        if name == 'MX':
            for q in ops:  # measurement flip: Z just before the measurement
                add(p, k, {}, {q: 1})
            continue
        if name == 'RX':
            for q in ops:
                add(p, start, {}, {q: 1})
            continue
        for q in set(data) | set(partners):
            if q in busy:
                continue
            for n, (xb, zb) in P1.items():
                add(p / 3, start, {q: xb}, {q: zb})
    return out


def rate(spec, G, p, W, proxy_label):
    faults = check_faults(spec, p)
    nflip = len(faults[0][1])
    zero = tuple([0] * nflip)
    for i, q in enumerate(spec['partners']):  # final partner measurement flips
        fl = [0] * nflip
        fl[nflip - len(spec['partners']) + i] = 1
        faults.append((p, tuple(fl), tuple([0] * len(spec['data'])), tuple([0] * len(spec['data']))))
    n = len(spec['data'])
    # faults after the final layer: data Paulis (gate error + W idle layers)
    after = []
    for i in range(n):
        for name, (xb, zb) in P1.items():
            after.append(((1 + W) * p / 3, xb << i, zb << i))
    cache = {}
    def wrong2(a, b, fx, fz):
        key = (a, b, fx, fz)
        if key not in cache:
            wa, _ = v.wrong_amp(spec, G, a, b, fx, fz)
            cache[key] = wa ** 2
        return cache[key]
    zeros = tuple([0] * n)
    single = sum(w * wrong2(a, b, 0, 0) for w, fl, a, b in faults if fl == zero)
    pairs = 0.0
    for (w1, f1, a1, b1), (w2, f2, a2, b2) in itertools.combinations(faults, 2):
        fl = tuple(x ^ y for x, y in zip(f1, f2))
        if fl != zero:
            continue
        a = tuple(x ^ y for x, y in zip(a1, a2)); b = tuple(x ^ y for x, y in zip(b1, b2))
        if a == zeros and b == zeros:
            continue
        pairs += w1 * w2 * wrong2(a, b, 0, 0)
    mixed = 0.0
    for w1, f1, a1, b1 in faults:
        if f1 != zero:
            continue
        for w2, fx, fz in after:
            mixed += w1 * w2 * wrong2(a1, b1, fx, fz)
    print(f'{proxy_label} p={p} W={W}: order-p term {single:.3e}; '
          f'pairs inside the check {pairs:.3e}; check fault x later data fault {mixed:.3e}; '
          f'total p^2 estimate {pairs + mixed:.3e}')


if __name__ == '__main__':
    T = np.diag([1, np.exp(1j * np.pi / 4)]); S = np.diag([1, 1j])
    for p in (1e-3, 5e-4):
        for W in (0, 2):
            rate(g.D3, T, p, W, 'd=3 T')
            rate(g.D3, S, p, W, 'd=3 S')
