"""Numerics for the worst-case noise theta~ of Buhrman et al., arXiv:quant-ph/0604141v2, Sec. 5.

For a one-qubit unitary U with Bloch rotation R, p_U is the least p such that
(1 - p) R + p T lies in the Clifford polytope conv{24 octahedral rotations}, for some T in
conv SO(3) (the Bloch matrices of unital one-qubit channels; a CPTP E with (1-p)U + pE a
mixture of Clifford unitaries must be unital). conv SO(3) is approximated from inside by
sampled rotations plus cutting planes, so the LP value is an upper estimate of p_U.

Run: python3 worst_case_noise.py   (needs numpy, scipy)
"""
import itertools

import numpy as np
from scipy.optimize import linprog, minimize
from scipy.spatial.transform import Rotation as Rot

# The 24 Clifford rotations: signed permutation matrices of determinant 1.
CLIFF = []
for perm in itertools.permutations(range(3)):
    for signs in itertools.product([1, -1], repeat=3):
        M = np.zeros((3, 3))
        for i, j in enumerate(perm):
            M[i, j] = signs[i]
        if np.isclose(np.linalg.det(M), 1):
            CLIFF.append(M)
CLIFF = np.array(CLIFF)
assert len(CLIFF) == 24


def so3_argmax(F):
    """max over S in SO(3) of <F, S>, and a maximizer."""
    U, s, Vt = np.linalg.svd(F)
    D = np.diag([1, 1, np.sign(np.linalg.det(U @ Vt))])
    S = U @ D @ Vt
    return np.sum(F * S), S


def p_upper(R, samples, rounds=20):
    """LP for p_U with T in the convex hull of `samples`, refined by cutting planes."""
    S = list(samples) + list(CLIFF)
    for _ in range(rounds):
        nq, nw = 24, len(S)
        Sa = np.array(S)
        c = np.zeros(nq + nw + 1)
        c[-1] = 1
        A, b = [], []
        for i in range(3):
            for j in range(3):
                row = np.zeros(nq + nw + 1)
                row[:nq] = CLIFF[:, i, j]
                row[nq:nq + nw] = -Sa[:, i, j]
                row[-1] = R[i, j]
                A.append(row)
                b.append(R[i, j])
        row = np.zeros(nq + nw + 1); row[:nq] = 1; A.append(row); b.append(1)
        row = np.zeros(nq + nw + 1); row[nq:nq + nw] = 1; row[-1] = -1; A.append(row); b.append(0)
        r = linprog(c, A_eq=np.array(A), b_eq=b,
                    bounds=[(0, None)] * (nq + nw) + [(0, 1)], method="highs")
        F = r.eqlin.marginals[:9].reshape(3, 3)
        S.append(so3_argmax(F)[1])
        S.append(so3_argmax(-F)[1])
    return r.fun


def p_lower(R):
    """The certified bound of the Lean file, with the functional F = R:
    p_U >= (3 - m) / 4 where m = max over Clifford rotations C of <R, C>."""
    m = max(np.sum(R * C) for C in CLIFF)
    return (3 - m) / 4


if __name__ == "__main__":
    samples = Rot.random(800, random_state=1).as_matrix()
    # Global search: random starts, then Nelder-Mead on the rotation vector.
    best, bestR = 0.0, None
    for R in Rot.random(300, random_state=2).as_matrix():
        v = p_upper(R, samples, rounds=2)
        if v > best:
            best, bestR = v, R
    f = lambda x: -p_upper(Rot.from_rotvec(x).as_matrix(), samples, rounds=2)
    res = minimize(f, Rot.from_matrix(bestR).as_rotvec(), method="Nelder-Mead",
                   options={"maxiter": 150})
    Rstar = Rot.from_rotvec(res.x).as_matrix()
    print("search maximum of the LP estimate of p_U:", -res.fun)
    print("at the rotation (angle, axis):", np.linalg.norm(res.x), res.x / np.linalg.norm(res.x))
    # The worst gate U0: rotation by 2 pi/3 about (sqrt 2, 0, -1)/sqrt 3.
    s = 1 / np.sqrt(2)
    R0 = np.array([[.5, .5, -s], [-.5, -.5, -s], [-s, s, 0]])
    print("U0: LP estimate (upper)", p_upper(R0, Rot.random(3000, random_state=1).as_matrix(), 40))
    print("U0: certified lower bound", p_lower(R0))
    print("(5 - 2 sqrt 2)/8 =", (5 - 2 * np.sqrt(2)) / 8)
    print("BCLLSU bounds: lower", 0.5 * (1 - 1 / np.sqrt(3)), "upper", 0.75 * (6 - 2 * np.sqrt(2)) / 7)
