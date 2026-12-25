# Can a stale-type lock of a small island be seeded from trivial messages and sustained by far
# anyons at nearly equal distances on both sides?  Setup: two long error runs [c-M-R, c-M) and
# [c+M, c+M+R) with R = 0.8M, so their near ends recede from the centre at speed 1, symmetrically, and random errors in [c-w, c+w).
# Report configurations whose centre region (|x - c| < M/2) keeps anyons longer than 4w + 2M/v + 10.
import sys, os, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lake_conjecture2'))
from sim1d import step_messages, feedback
def run(v, M, R, centre, tmax):
    w = len(centre)//2; N = 2*(M + R) + 4*R + 200; c = N//2
    err = np.zeros(N, int); err[c-M-R:c-M] = 1; err[c+M:c+M+R] = 1; err[c-w:c-w+len(centre)] = centre
    a = (err + np.roll(err, 1)) % 2; mp = np.zeros(N, int); mm = np.zeros(N, int)
    last = 0
    for t in range(tmax):
        for _ in range(v): mp, mm = step_messages(a, mp, mm, 10**9)
        a, e = feedback(a, mp, mm)
        if a[c-M//2:c+M//2].any(): last = t+1
    return last
v = int(sys.argv[1]); rng = np.random.default_rng(int(sys.argv[2])); n = int(sys.argv[3])
worst = (0, None)
for i in range(n):
    w = int(rng.integers(2, 4*v)); M = int(rng.integers(4*v, 20*v)); R = int(0.8*M)
    half = (rng.random(w) < rng.uniform(0.2, 0.8)).astype(int)
    centre = np.concatenate([half, half[::-1]]) if rng.random() < 0.5 else (rng.random(2*w) < rng.uniform(0.2, 0.8)).astype(int)
    last = run(v, M, R, centre, 3*M)
    ratio = last/(4*w + 2*M/v + 10)
    if ratio > worst[0]: worst = (ratio, (w, M, last, ''.join(map(str, centre))))
print('v', v, 'trials', n, 'worst ratio last/(4w+2M/v+10)', round(worst[0], 3), worst[1])
