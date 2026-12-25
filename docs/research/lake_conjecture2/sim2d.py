"""Lake, arXiv:2506.03266, Definition 3.4: 2D message-passing decoder on an L x L torus.
The main block reports the mean decoding time under i.i.d. noise."""
import numpy as np
# Lake 2D message passing (Def 3.4), torus LxL, axes a=0 (x), a=1 (y). Messages m[s][a] arrays, s in {+1:0, -1:1}.
def perp_shift_min_any(arr, a):
    # arrays shifted by +-1 along the axis perpendicular to a (and 0): return list of 3 arrays
    b = 1 - a
    return [arr, np.roll(arr, 1, axis=b), np.roll(arr, -1, axis=b)]
def msg_step(A, M, mmax):
    new = {}
    for a in (0, 1):
        for si, s in ((0, 1), (1, -1)):
            # m^{s a}_r sourced from C^{(a)}_{r - s e_a}: shift arrays by +s along a (value at r taken from r - s e_a)
            As = np.roll(A, s, axis=a); Ms = np.roll(M[(si, a)], s, axis=a)
            anyA = np.zeros_like(A, bool)
            for x in perp_shift_min_any(As, a): anyA |= x.astype(bool)
            cand = [np.where(x > 0, x, 10**9) for x in perp_shift_min_any(Ms, a)]
            mn = np.minimum(np.minimum(cand[0], cand[1]), cand[2])
            val = np.where(anyA, 1, np.where(mn < 10**9, mn + 1, 0))
            val = np.where(val > mmax, 0, val)
            new[(si, a)] = val
    return new
def feedback(A, M):
    L = A.shape[0]; D = 2
    best = np.full(A.shape, np.inf); dirn = np.zeros(A.shape + (2,), int)  # move vector
    for a in (0, 1):
        for si, s in ((0, 1), (1, -1)):
            m = M[(si, a)].astype(float)
            key = np.where(m > 0, m + s * (a + 1) / (D + 1), np.inf)
            upd = key < best
            best = np.where(upd, key, best)
            mv = np.zeros(A.shape + (2,), int); mv[..., a] = -s   # message from anyon on -s side: move -s
            dirn = np.where(upd[..., None], mv, dirn)
    E = np.zeros((2,) + A.shape, int)  # E[a][r]: X on edge <r, r+e_a>
    for a in (0, 1):
        plus = (A == 1) & (dirn[..., a] == 1)
        minus_next = np.roll((A == 1) & (dirn[..., a] == -1), -1, axis=a)
        E[a] = (plus | minus_next).astype(int)
    flip = np.zeros(A.shape, int)
    for a in (0, 1):
        flip ^= E[a] ^ np.roll(E[a], 1, axis=a)
    return A ^ flip
def decode(A, v=3, mmax=None, tmax=20000):
    L = A.shape[0]; mmax = mmax or L
    M = {(si, a): np.zeros(A.shape, int) for si in (0, 1) for a in (0, 1)}
    t = 0
    while A.any():
        for _ in range(v): M = msg_step(A, M, mmax)
        A = feedback(A, M); t += 1
        if t >= tmax: return None
    return t
if __name__ == "__main__":
    rng = np.random.default_rng(0)
    for L in [16, 32, 64, 128, 256]:
        ts = []
        for _ in range(40):
            ex = (rng.random((L, L)) < .03).astype(int); ey = (rng.random((L, L)) < .03).astype(int)
            A = (ex ^ np.roll(ex, 1, 0) ^ ey ^ np.roll(ey, 1, 1)).astype(int)
            ts.append(decode(A))
        ts = [x for x in ts if x is not None]
        print(L, round(np.log(L), 2), np.mean(ts), max(ts), len(ts))
