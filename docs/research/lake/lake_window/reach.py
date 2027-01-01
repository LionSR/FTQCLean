# Exhaustive reachability test for Lemma S (no period-2 lock seeded from trivial messages).
# All error sets inside a window of width w (2^w sets), optionally flanked by two error runs of
# length R at distance s on each side, decoded at speed v from trivial messages (Lake Def. 3.1,
# batched over all sets). Detected:
#   P2: an anyon at site x makes a move AWAY from its nearer neighbour with both readings nonzero
#       at step t, and again from the same site in the same direction at step t + 2;
#   LOCK: anyon positions periodic with period 2 for >= 6 consecutive steps while anyons remain in
#       the central window.
import sys, numpy as np
def batch_run(E, v, T):
    B, N = E.shape
    a = (E ^ np.roll(E, 1, axis=1)).astype(np.int64); mp = np.zeros((B, N), np.int64); mm = np.zeros((B, N), np.int64)
    hist_a = []; away = []
    for t in range(T):
        for _ in range(v):
            la = np.roll(a, 1, axis=1); lm = np.roll(mp, 1, axis=1)
            mp = np.where(la == 1, 1, np.where(lm != 0, lm + 1, 0))
            ra = np.roll(a, -1, axis=1); rm = np.roll(mm, -1, axis=1)
            mm = np.where(ra == 1, 1, np.where(rm != 0, rm + 1, 0))
        hp = mp > 0; hm = mm > 0
        f = np.zeros_like(a)
        f[hp & ~hm] = -1; f[~hp & hm] = 1; f[hp & hm & (mp < mm)] = -1; f[hp & hm & (mm < mp)] = 1
        f = f * a
        # nearer neighbour side for every anyon (exact current distances)
        idx = np.arange(N)[None, :].repeat(B, 0)
        pos = np.where(a == 1, idx, -10**9)
        leftpos = np.maximum.accumulate(np.roll(pos, 1, axis=1) * 1, axis=1)  # nearest anyon strictly left (wrap ignored by padding)
        posr = np.where(a == 1, idx, 10**9)
        rightpos = np.minimum.accumulate(np.roll(posr, -1, axis=1)[:, ::-1], axis=1)[:, ::-1]
        dl = idx - leftpos; dr = rightpos - idx
        nearer = np.where(dl < dr, -1, np.where(dr < dl, 1, 0))
        aw = (a == 1) & (f != 0) & (f == -nearer) & (nearer != 0) & hp & hm & ((dl < 10**8) | (dr < 10**8))
        away.append(aw & (f == 1)); away[-1] = np.stack([aw & (f == 1), aw & (f == -1)])
        hist_a.append(a.copy())
        e = ((a == 1) & (f == 1)) | ((np.roll(a, -1, axis=1) == 1) & (np.roll(f, -1, axis=1) == -1))
        e = e.astype(np.int64)
        a = (a + e + np.roll(e, 1, axis=1)) % 2
    return hist_a, away
def test(w, v, s, R, T):
    pad = 2*T + 10; off = pad + (R + s if R else 0); N = off + w + (s + R if R else 0) + pad
    B = 1 << w
    E = np.zeros((B, N), np.int64)
    bits = ((np.arange(B)[:, None] >> np.arange(w)[None, :]) & 1)
    E[:, off:off+w] = bits
    if R: E[:, off-s-R:off-s] = 1; E[:, off+w+s:off+w+s+R] = 1
    hist, away = batch_run(E, v, T)
    p2 = np.zeros(B, bool)
    for t in range(T-2):
        for d in (0, 1):
            p2 |= (away[t][d] & away[t+2][d]).any(axis=1)
    lock = np.zeros(B, bool); run_ = np.zeros(B, np.int64)
    lo, hi = off - (s//2 if R else 0), off + w + (s//2 if R else 0)
    for t in range(2, T):
        same = (hist[t] == hist[t-2]).all(axis=1) & ~(hist[t] == hist[t-1]).all(axis=1) & hist[t][:, lo:hi].any(axis=1)
        run_ = np.where(same, run_ + 1, 0); lock |= run_ >= 6
    return p2, lock
if __name__ == '__main__':
    v = int(sys.argv[1]); s = int(sys.argv[2]); R = int(sys.argv[3]); T = int(sys.argv[4])
    for w in [int(x) for x in sys.argv[5].split(',')]:
        p2, lock = test(w, v, s, R, T)
        ex = np.nonzero(p2)[0][:3]
        print(f'v={v} w={w} far runs (s={s}, R={R}) T={T}: P2 seeds={p2.sum()} locks={lock.sum()} of {1<<w}; examples {[format(int(i), "0%db" % w)[::-1] for i in ex]}', flush=True)
def max_time(w, v, s, R, T):
    pad = 2*T + 10; off = pad + (R + s if R else 0); N = off + w + (s + R if R else 0) + pad
    B = 1 << w; E = np.zeros((B, N), np.int64)
    E[:, off:off+w] = ((np.arange(B)[:, None] >> np.arange(w)[None, :]) & 1)
    if R: E[:, off-s-R:off-s] = 1; E[:, off+w+s:off+w+s+R] = 1
    hist, _ = batch_run(E, v, T)
    alive = np.array([h.any(axis=1) for h in hist])  # T x B
    last = np.where(alive.any(axis=0), T - np.argmax(alive[::-1], axis=0), 0)
    return int(last.max()), int(np.argmax(last))
