import sys, numpy as np
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lake_conjecture2'))
from sim1d import step_messages, feedback
# two facing ends X<Y with far partners a=X-s, b=Y+s (runs [a,X) and [Y,b) are errors),
# plus "ghost" pairs just outside X (left) and right of Y to induce early recession.
def trial(rng, v):
    D = int(rng.integers(6, 60)); s = int(rng.integers(int(2.6*D), int(3.5*D)))
    pad = 4*s + 50
    X = pad + s; Y = X + D; a = X - s; b = Y + s
    L = b + pad
    err = np.zeros(L, int); err[a:X] = 1; err[Y:b] = 1
    # ghosts: small error runs in the gap near each end (merge debris), random
    for _ in range(int(rng.integers(0, 3))):
        g = int(rng.integers(1, 4)); c = int(rng.integers(X+2, Y-2-g)) if Y-2-g > X+2 else X+2
        err[c:c+g] ^= 1
    an = (err + np.roll(err, 1)) % 2
    mp = np.zeros(L, int); mm = np.zeros(L, int)
    hist = []
    for t in range(6*s):
        A = sorted(np.nonzero(an)[0])
        hist.append(A)
        if len(A) < 2: break
        for _ in range(v): mp, mm = step_messages(an, mp, mm, L)
        an, _ = feedback(an, mp, mm)
    return D, s, hist
def analyze(D, s, hist, v):
    # track the inner pair: after ghosts vanish, anyons = [a,X,Y,b] (4); find first t with 4 anyons,
    # T0 := that time + ceil(2*D/(v-1)) + 2 (ghost messages cleared). count non-approaching steps after T0.
    T4 = next((t for t,A in enumerate(hist) if len(A)==4), None)
    if T4 is None: return None
    T0 = T4 + int(np.ceil((2*D+2)/(v-1))) + 2
    wrong = []; last = None
    for t in range(T0, len(hist)-1):
        A, B = hist[t], hist[t+1]
        if len(A)!=4 or len(B)!=4: break
        dx = B[1]-A[1]; dy = B[2]-A[2]
        if dx != 1 or dy != -1: wrong.append(t); last = t
    return T4, T0, len(wrong), (None if last is None else last - T0)
rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 0)
v = int(sys.argv[1])
worst = 0; worstlast = 0; nw = 0; n=0
for _ in range(300):
    D, s, hist = trial(rng, v)
    r = analyze(D, s, hist, v)
    if r is None: continue
    n += 1
    if r[2] > 0: nw += 1
    worst = max(worst, r[2]);
    if r[3] is not None: worstlast = max(worstlast, r[3]/max(1,D/v))
print('v',v,'trials',n,'with wrong steps after T0',nw,'max wrong',worst,'max (last wrong - T0)/(D/v)',round(worstlast,2))
