import sys, numpy as np
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lake_conjecture2'))
from sim1d import step_messages, feedback
v = int(sys.argv[1]); rng = np.random.default_rng(int(sys.argv[2])); N = int(sys.argv[3])
worst = 0; info = None
def run(pat):
    w = len(pat); pad = 4*w + 10; L = w + 2*pad
    err = np.zeros(L, int); err[pad:pad+w] = pat
    an = (err + np.roll(err, 1)) % 2
    mp = np.zeros(L, int); mm = np.zeros(L, int); t = 0
    while an.any():
        for _ in range(v): mp, mm = step_messages(an, mp, mm, L)
        an, _ = feedback(an, mp, mm); t += 1
        if t > 20*w: return None
    return t
for k in range(N):
    kind = k % 3
    if kind == 0:
        w = int(rng.integers(16, 64)); pat = (rng.random(w) < rng.uniform(0.1, 0.9)).astype(int)
    elif kind == 1:   # runs separated by gaps v+1 and multiples, random run lengths
        parts = []
        for _ in range(int(rng.integers(2, 6))):
            parts += [1]*int(rng.integers(1, 3*v+6)) + [0]*int(rng.choice([v+1, v, v+2, 2*v+1]))
        pat = np.array(parts[:-1] if parts[-1]==0 else parts)
    else:             # two runs with a small debris run in the gap
        a = int(rng.integers(1, 4*v)); g = v + 1 + int(rng.integers(0, 3*v)); b = int(rng.integers(1, 4*v))
        gap = [0]*g; c = int(rng.integers(0, g)); gap[c] = 1
        pat = np.array([1]*a + gap + [1]*b)
    w = len(pat); t = run(pat)
    if t is None: print('NON-TERMINATING (>20w):', pat.tolist()); continue
    if t / w > worst: worst = t / w; info = (t, w, pat.tolist())
print('v', v, 'max T/w', round(worst, 2), info if worst > 1.2 else '')
