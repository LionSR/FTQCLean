import sys, numpy as np
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lake_conjecture2'))
from sim1d import step_messages, feedback
v = int(sys.argv[1]); rng = np.random.default_rng(int(sys.argv[2]))
best=0
for trial in range(3000):
    D = v + 1; s = 40*D
    pad = 3*s + 20
    X = pad + s; Y = X + D; a = X - s; b = Y + s; L = b + pad
    err = np.zeros(L, int); err[a:X] = 1; err[Y:b] = 1
    an = (err + np.roll(err, 1)) % 2
    mp = np.zeros(L, int); mm = np.zeros(L, int)
    lo, hi = X - 3*D, Y + 3*D
    mp[lo:hi] = rng.integers(0, 4*D, hi-lo); mm[lo:hi] = rng.integers(0, 4*D, hi-lo)
    gaps=[]; xs=[]
    for t in range(400):
        A = np.nonzero(an)[0]
        if len(A) != 4: break
        gaps.append(A[2]-A[1]); xs.append(A[1])
        for _ in range(v): mp, mm = step_messages(an, mp, mm, L)
        an, _ = feedback(an, mp, mm)
    g=np.array(gaps)
    run = 0
    for k in range(len(g)):
        if g[k]==D: run+=1
        else: break
    if run>best: best=run; info=(len(g), g[:12].tolist(), g[-5:].tolist(), xs[:12])
print('v',v,'longest initial lock at gap v+1:',best,'steps', info)
