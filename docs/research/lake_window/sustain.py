# Is a seeded two-anyon lock sustained by LIVE far anyons? Pair X = 0, Y = v + 1 (errors [0, v+1)),
# seeded with the counterexample's stale fields (lake_erosion_stale.md) only within distance S0 of
# the pair, zero elsewhere. Far error runs [-s-R, -s) and [v+1+s, v+1+s+R) give genuine far readings.
# Report how long anyons remain within [-s/2, v+1+s/2].
import sys, os, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lake_conjecture2'))
from sim1d import step_messages, feedback
def run(v, Nst, S0, s, R, tmax):
    off = s + R + 50; L = 2*off + v + 1 + 50
    err = np.zeros(L, int); err[off:off+v+1] = 1
    if R > 0: err[off-s-R:off-s] = 1; err[off+v+1+s:off+v+1+s+R] = 1
    a = (err + np.roll(err, 1)) % 2
    mp = np.zeros(L, int); mm = np.zeros(L, int)
    for i in range(L):
        r = i - off
        if abs(r) <= S0 or abs(r-(v+1)) <= S0:
            mp[i] = max(0, 2*Nst + 1 + r//v); mm[i] = max(0, 2*Nst + 2 - r//v)
    mp[off+1] = 1
    last = 0
    for t in range(tmax):
        # the stale fields are the state after step -1, i.e. before the substeps of step 0
        for _ in range(v): mp, mm = step_messages(a, mp, mm, 10**9)
        a, e = feedback(a, mp, mm)
        if a[off - s//2: off + v + 1 + s//2].any(): last = t + 1
    return last
if __name__ != "__main__": raise SystemExit
v = int(sys.argv[1])
for Nst in [5, 20]:
    for S0 in [2*v, 10**6]:
        for s, R in [(4*(v+1), 0), (4*(v+1), 3*(v+1)), (4*(v+1), 30*(v+1)), (20*(v+1), 15*(v+1))]:
            print(f'v={v} N={Nst} seed radius={S0 if S0 < 10**6 else "all"} s={s} R={R}: pair region alive until t = {run(v, Nst, S0, s, R, 600)}')
