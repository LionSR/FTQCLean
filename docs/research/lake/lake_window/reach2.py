# Exhaustive reachability, chunked, v = 4 and 6. For every error set of width w (trivial messages,
# no far runs) it measures:
#   LOCK  : anyon positions periodic with period 2 for >= 6 consecutive steps;
#   P2    : as in reach.py (away-move from the nearer neighbour with both readings nonzero,
#           repeated from the same site and direction two steps later);
#   kappa : cubic-barrier's X-lateness (lake_nl.md, xev.py): for an outward move of the leftmost or
#           rightmost anyon with both readings old relative to tau (0 or > (t-tau+1)v), with tau the
#           smallest such, kappa = (t-tau)(v-1)/span(tau); the maximum over the run.
#   T     : decoding time.
import sys, numpy as np
def chunk(bits, v, T):
    B, w = bits.shape; pad = T + 4; N = w + 2*pad
    E = np.zeros((B, N), np.int64); E[:, pad:pad+w] = bits
    a = (E ^ np.roll(E, 1, axis=1)).astype(np.int64); mp = np.zeros_like(a); mm = np.zeros_like(a)
    idx = np.arange(N)[None, :]
    spans = np.zeros((T, B), np.int64); hist = []; away = []
    kap = np.zeros(B); dec = np.full(B, T)
    for t in range(T):
        alive = a.any(axis=1)
        dec = np.where((dec == T) & ~alive, t, dec)
        lo = np.where(alive, np.argmax(a, axis=1), 0); hi = np.where(alive, N - 1 - np.argmax(a[:, ::-1], axis=1), 0)
        spans[t] = hi - lo
        for _ in range(v):
            la = np.roll(a, 1, axis=1); lm = np.roll(mp, 1, axis=1); mp = np.where(la == 1, 1, np.where(lm != 0, lm + 1, 0))
            ra = np.roll(a, -1, axis=1); rm = np.roll(mm, -1, axis=1); mm = np.where(ra == 1, 1, np.where(rm != 0, rm + 1, 0))
        hp = mp > 0; hm = mm > 0
        f = np.zeros_like(a); f[hp & ~hm] = -1; f[~hp & hm] = 1; f[hp & hm & (mp < mm)] = -1; f[hp & hm & (mm < mp)] = 1; f *= a
        # kappa for the two extreme anyons
        rows = np.arange(B)
        for x, outdir in ((hi, 1), (lo, -1)):
            ok = alive & (hi > lo) & (f[rows, x] == outdir)
            m1 = mp[rows, x]; m2 = mm[rows, x]
            def tmin(m):
                return np.where(m == 0, 0, np.maximum(0, t + 2 - (m + v - 1)//v))  # smallest tau with m > (t-tau+1)v
            tau = np.maximum(tmin(m1), tmin(m2))
            ok &= tau <= t
            sp = spans[np.minimum(tau, t), rows]
            r = np.where(ok & (sp > 0), (t - tau)*(v - 1)/np.maximum(sp, 1), 0)
            kap = np.maximum(kap, r)
        pos = np.where(a == 1, idx, -10**9); leftpos = np.maximum.accumulate(np.roll(pos, 1, axis=1), axis=1)
        posr = np.where(a == 1, idx, 10**9); rightpos = np.minimum.accumulate(np.roll(posr, -1, axis=1)[:, ::-1], axis=1)[:, ::-1]
        dl = idx - leftpos; dr = rightpos - idx
        nearer = np.where(dl < dr, -1, np.where(dr < dl, 1, 0))
        aw = (a == 1) & (f != 0) & (f == -nearer) & (nearer != 0) & hp & hm & ((dl < 10**8) | (dr < 10**8))
        away.append(np.stack([aw & (f == 1), aw & (f == -1)])); hist.append(a.copy())
        e = (((a == 1) & (f == 1)) | ((np.roll(a, -1, axis=1) == 1) & (np.roll(f, -1, axis=1) == -1))).astype(np.int64)
        a = (a + e + np.roll(e, 1, axis=1)) % 2
    p2 = np.zeros(B, bool)
    for t in range(T - 2):
        for d in (0, 1): p2 |= (away[t][d] & away[t+2][d]).any(axis=1)
    lock = np.zeros(B, bool); run_ = np.zeros(B, np.int64)
    for t in range(2, T):
        same = (hist[t] == hist[t-2]).all(axis=1) & ~(hist[t] == hist[t-1]).all(axis=1) & hist[t].any(axis=1)
        run_ = np.where(same, run_ + 1, 0); lock |= run_ >= 6
    return p2, lock, kap, dec
if __name__ == '__main__':
    v = int(sys.argv[1]); w = int(sys.argv[2]); T = int(sys.argv[3]); C = 1 << int(sys.argv[4]) if len(sys.argv) > 4 else 1 << 14
    tot_p2 = 0; tot_lock = 0; kmax = 0.0; karg = None; dmax = 0; darg = None
    for start in range(0, 1 << w, C):
        ids = np.arange(start, min(start + C, 1 << w))
        bits = ((ids[:, None] >> np.arange(w)[None, :]) & 1)
        p2, lock, kap, dec = chunk(bits, v, T)
        tot_p2 += int(p2.sum()); tot_lock += int(lock.sum())
        i = int(np.argmax(kap));
        if kap[i] > kmax: kmax = float(kap[i]); karg = int(ids[i])
        j = int(np.argmax(dec))
        if dec[j] > dmax: dmax = int(dec[j]); darg = int(ids[j])
    fmt = lambda i: format(i, '0%db' % w)[::-1] if i is not None else None
    print(f'v={v} w={w} T={T}: sets={1<<w} LOCK={tot_lock} P2={tot_p2} max kappa={kmax:.3f} ({fmt(karg)}) max decoding time={dmax} ({fmt(darg)})', flush=True)
