import sys, numpy as np
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lake_conjecture2'))
from sim1d import step_messages, feedback
L = int(sys.argv[1]); v = int(sys.argv[2])
maxT = 0; cyc = 0
for mask in range(2**L):
    err = np.array([(mask >> i) & 1 for i in range(L)])
    an = (err + np.roll(err, 1)) % 2
    mp = np.zeros(L, int); mm = np.zeros(L, int); seen = set(); t = 0
    while an.any():
        key = (an.tobytes(), mp.tobytes(), mm.tobytes())
        if key in seen: cyc += 1; break
        seen.add(key)
        for _ in range(v): mp, mm = step_messages(an, mp, mm, L)
        an, _ = feedback(an, mp, mm); t += 1
    maxT = max(maxT, t)
print('ring L', L, 'v', v, 'max T', maxT, 'cycles', cyc)
