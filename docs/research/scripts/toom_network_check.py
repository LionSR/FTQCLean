"""Toom's rule on K labels (a block and a sector), with additions E_j += E_i between the rounds.

One label is one kind of error of one 4D toric code. A transversal CNOT adds the errors of one label
to another one. Independent errors on faces and syndromes, rate p, T rounds, then L clean rounds.
Printed: the mean density of marked edges in the second half, and the runs in which a label ends
with a syndrome or a nontrivial class.
"""
import itertools, sys
import numpy as np
D = 4
PAIRS = list(itertools.combinations(range(D), 2))
def boundary(E):
    """E[..., face pair, x]; edges s[..., i, x] = sum over j != i of E{i,j}(v) + E{i,j}(v - e_j)."""
    s = np.zeros(E.shape[:1] + (D,) + E.shape[2:], bool)
    for f, (i, j) in enumerate(PAIRS):
        s[:, i] ^= E[:, f] ^ np.roll(E[:, f], 1, axis=1 + j)
        s[:, j] ^= E[:, f] ^ np.roll(E[:, f], 1, axis=1 + i)
    return s
def toom(E, s):
    for f, (i, j) in enumerate(PAIRS): E[:, f] ^= s[:, i] & s[:, j]
def nontrivial(E):
    """The parity of the faces {i,j} over the plane in the other two directions, at one position."""
    out = np.zeros(E.shape[0], bool)
    for f, (i, j) in enumerate(PAIRS):
        idx = [slice(None)] * 5; idx[1 + i] = 0; idx[1 + j] = 0
        rest = E[:, f][tuple(idx)]
        out |= rest.reshape(E.shape[0], -1).sum(1) % 2 == 1
    return out
def run(L, K, p, T, gates, rng):
    E = np.zeros((K, 6) + (L,) * 4, bool); dens = []
    for t in range(T):
        if gates:
            perm = rng.permutation(K)
            for a, b in zip(perm[::2], perm[1::2]): E[b] ^= E[a]
        E ^= rng.random(E.shape) < p
        s = boundary(E) ^ (rng.random((K, 4) + (L,) * 4) < p)
        toom(E, s)
        if t >= T // 2: dens.append(boundary(E).mean())
    for _ in range(3 * L): toom(E, boundary(E))
    return np.mean(dens), int((boundary(E).reshape(K, -1).any(1) | nontrivial(E)).sum())
if __name__ == "__main__":
    rng = np.random.default_rng(1)
    for L in (6, 8):
        for p in (0.001, 0.003, 0.006, 0.01):
            for gates in (False, True):
                r = [run(L, 4, p, 60, gates, rng) for _ in range(5)]
                print(f"L={L} p={p} gates={gates}: density {np.mean([x[0] for x in r]):.4f}, "
                      f"failed labels {sum(x[1] for x in r)} of 20")
