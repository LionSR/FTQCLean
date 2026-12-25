"""Lake, arXiv:2506.03266, Definition 3.1: 1D message-passing decoder on a ring of L sites.
An anyon moves towards the side whose message is smaller; no move on a tie."""
import numpy as np, sys
# Lake 1D message-passing decoder, ring of L sites, anyons sigma=-1 <-> a[r]=1.
# edges <r,r+1>. messages mp (from left, travel +), mm (from right, travel -), values 0..mmax (0 = none).
def step_messages(a, mp, mm, mmax):
    # A^(1): m+_r = 1 if anyon at r-1 else (m+_{r-1}+1 if m+_{r-1}!=0 else 0)
    left_a = np.roll(a, 1); left_m = np.roll(mp, 1)
    newp = np.where(left_a == 1, 1, np.where(left_m != 0, left_m + 1, 0))
    right_a = np.roll(a, -1); right_m = np.roll(mm, -1)
    newm = np.where(right_a == 1, 1, np.where(right_m != 0, right_m + 1, 0))
    newp = np.where(newp > mmax, 0, newp); newm = np.where(newm > mmax, 0, newm)
    return newp, newm
def feedback(a, mp, mm):
    # f_r = sgn(-m+ + m-) with 0 meaning absent: Lake: if only one nonzero, move toward it.
    # m+ nonzero = anyon to the left; move left (-1) ... definition: f = sgn(-m+ + m-): if m-=0, m+>0 -> f=-1 (left). ok if 0 treated as +inf?
    # Paper: "If only m^± nonzero -> move along ∓"? text: only m+ nonzero (signal from left) -> move along -, i.e. left. With f=sgn(-m+ + m-) and m-=0: f=-1: left. good.
    # both nonzero: move toward smaller. m+<m- -> f=+1?? sgn(-m+ + m-)>0 -> right. But smaller m+ means closer anyon on LEFT.
    # Paper text: "moved along ± if m∓ < m±"... we follow the text semantics: move toward the closer anyon.
    L = len(a)
    f = np.zeros(L, dtype=int)
    hp = mp > 0; hm = mm > 0
    f[hp & ~hm] = -1
    f[~hp & hm] = 1
    both = hp & hm
    f[both & (mp < mm)] = -1
    f[both & (mm < mp)] = 1
    # X on edge <r,r+1> if (a_r and f_r=+1) or (a_{r+1} and f_{r+1}=-1)
    e = ((a == 1) & (f == 1)) | ((np.roll(a, -1) == 1) & (np.roll(f, -1) == -1))
    e = e.astype(int)
    a = (a + e + np.roll(e, 1)) % 2
    return a, e
def decode(a, v, mmax, tmax=10**6):
    L = len(a); mp = np.zeros(L, int); mm = np.zeros(L, int); corr = np.zeros(L, int)
    t = 0
    while a.any():
        for _ in range(v): mp, mm = step_messages(a, mp, mm, mmax)
        a, e = feedback(a, mp, mm); corr ^= e; t += 1
        if t > tmax: return None, corr
    return t, corr
def iid(L, p, rng):
    err = (rng.random(L) < p).astype(int)   # error on edge <r,r+1>
    a = (err + np.roll(err, 1)) % 2
    return err, a
if __name__ == "__main__":
    rng = np.random.default_rng(1)
    v = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    p = float(sys.argv[2]) if len(sys.argv) > 2 else 0.1
    for L in [64, 256, 1024, 4096, 16384]:
        ts = []; fails = 0
        for _ in range(200 if L <= 4096 else 50):
            err, a = iid(L, p, rng)
            t, corr = decode(a, v, L)
            ts.append(t)
            res = err ^ corr
            if res.sum() not in (0, L): print("bad residual"); 
            if res.sum() == L: fails += 1
        print(L, np.log(L), np.mean(ts), np.max(ts), fails)
