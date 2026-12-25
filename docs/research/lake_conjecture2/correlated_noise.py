"""Mean decoding time of the 1D decoder (sim1d.py, v = 3) under two p-bounded noise models with
local correlations: a hidden quiet/noisy Markov chain, and bursts of 4 errors plus i.i.d. noise."""
import numpy as np, sys
from sim1d import decode, step_messages, feedback
rng = np.random.default_rng(7)
def markov(L, p, eps, rng):
    # hidden quiet/noisy chain (switch prob eps), errors iid rate p in noisy state only: p-bounded, local correlations
    s = np.zeros(L, int); s[0] = rng.random() < 0.5
    sw = rng.random(L) < eps
    s = np.cumsum(sw) % 2
    err = ((rng.random(L) < p) & (s == 1)).astype(int)
    return err, (err + np.roll(err, 1)) % 2
def burst(L, p, k, rng):
    # each site starts a burst of k consecutive errors with prob p**k (p-bounded up to constants), plus iid p
    err = (rng.random(L) < p).astype(int)
    starts = np.nonzero(rng.random(L) < p**k)[0]
    for s0 in starts: err[(s0 + np.arange(k)) % L] = 1
    return err, (err + np.roll(err, 1)) % 2
v = 3
for name, gen in [("markov p=.2 eps=.05", lambda L: markov(L, .2, .05, rng)),
                  ("burst p=.15 k=4", lambda L: burst(L, .15, 4, rng))]:
    for L in [256, 1024, 4096, 16384]:
        ts = []; fails = 0
        for _ in range(60):
            err, a = gen(L)
            t, corr = decode(a, v, L)
            ts.append(t); fails += int((err ^ corr).sum() == L)
        print(name, L, round(np.log(L), 2), np.mean(ts), max(ts), fails)
