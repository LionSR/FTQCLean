"""Lake's Gerrymandered operator S^l(X) (arXiv:2506.03266, proof of the Gerrymandering
proposition) embedded in i.i.d. background noise, decoded by the 1D message-passing
automaton of Definition 3.1 (sim1d.py), speed v = 3, m_max = L.

Usage: python3 gerrymander.py n l q trials seed [mask]
Prints one line per trial: t_dec / r, where r = n^l is the extent of the pattern.
The pattern's error sites are forced to be errors; every other site of the ring
(L = 3 r + 50) independently carries an error with probability q. With the optional
argument `mask`, the background is removed from the pattern's error sites and their
two neighbours.
"""
import sys
import numpy as np
from sim1d import decode


def pattern(n, l):
    """S(O) = O^{(n-1)} followed by |O| identities, starting from O = X."""
    op = np.array([1])
    for _ in range(l):
        op = np.concatenate([np.tile(op, n - 1), np.zeros(len(op), int)])
    return op


def trial(n, l, q, rng, v=3, mask=False):
    pat = pattern(n, l)
    r = len(pat)
    L = 3 * r + 50
    err = (rng.random(L) < q).astype(int)
    if mask:
        for i in np.nonzero(pat)[0]:
            err[r + i - 1: r + i + 2] = 0
    err[r:2 * r] |= pat
    a = (err + np.roll(err, 1)) % 2
    t, _ = decode(a, v, L, tmax=20 * L)
    return t / r


if __name__ == "__main__":
    n, l, q, trials, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), \
        int(sys.argv[4]), int(sys.argv[5])
    mask = len(sys.argv) > 6 and sys.argv[6] == "mask"
    rng = np.random.default_rng(seed)
    for _ in range(trials):
        print("%.4f" % trial(n, l, q, rng, mask=mask), flush=True)
