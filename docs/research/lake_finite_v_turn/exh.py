import sys, numpy as np
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lake_conjecture2'))
from sim1d import step_messages, feedback
w = int(sys.argv[1]); v = int(sys.argv[2])
pad = 5*w + 10; L = w + 2*pad
worst = (0, None); hist = {}
for mask in range(1, 2**w):
    if not (mask & 1): continue           # normalise: leftmost edge is an error
    err = np.zeros(L, int)
    for i in range(w):
        if mask >> i & 1: err[pad+i] = 1
    an = (err + np.roll(err, 1)) % 2
    mp = np.zeros(L, int); mm = np.zeros(L, int)
    t = 0
    while an.any():
        for _ in range(v): mp, mm = step_messages(an, mp, mm, L)
        an, _ = feedback(an, mp, mm); t += 1
        if t > 40*w: break
    hist[t] = hist.get(t, 0) + 1
    if t > worst[0]: worst = (t, bin(mask))
print('w', w, 'v', v, 'max T', worst, 'T>4w:', sum(c for T, c in hist.items() if T > 4*w))
