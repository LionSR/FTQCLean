"""The isotropic local rule of Dennis-Kitaev-Landahl-Preskill (quant-ph/0110143, Sec. X.B),
restricted to errors in one coordinate plane of the four-dimensional torus, with perfect syndromes.

If all errors lie in one plane, a face outside the plane has at most one marked edge, so it never
flips and the errors stay in the plane.  In the plane a face flips if 3 or 4 of its neighbours
differ from it, and with probability 1/2 if exactly 2 differ.  Faces are updated in the two
checkerboard classes (faces of one class share no edge); one round is both classes.
Noise after each class: independent candidates of rate p.  "one-sided": a candidate is used only if
it creates an error (allowed for local stochastic noise).  "symmetric": every candidate is used.
For comparison, Toom's rule: a face takes the majority of itself, its north and its east neighbour.
Simulation only; nothing here is a proof."""
import numpy as np

def run(L, p, R, rounds, rule, noise, rng):
    e = np.zeros((L, L), bool); a = (L - R) // 2; e[a:a+R, a:a+R] = True
    cls = np.add.outer(np.arange(L), np.arange(L)) % 2
    for t in range(1, rounds + 1):
        for c in (0, 1):
            if rule == 'dklp':
                n = sum((np.roll(e, s, x) != e).astype(int) for s in (1, -1) for x in (0, 1))
                flip = (n >= 3) | ((n == 2) & (rng.random((L, L)) < .5))
                e = e ^ (flip & (cls == c))
                cand = (rng.random((L, L)) < p) & (cls == c)
            elif c == 0:
                e = (np.roll(e, 1, 0).astype(int) + np.roll(e, 1, 1) + e) >= 2
                cand = rng.random((L, L)) < p
            else:
                continue
            e = (e | cand) if noise == 'one-sided' else (e ^ cand)
        if e.mean() > .95: return t, e.mean()
    return None, e.mean()

if __name__ == '__main__':
    rng = np.random.default_rng(1)
    print('rule noise L p R0 : rounds until 95% of the plane is in error (None: not reached), density')
    for L in (64, 128, 256):
        for p in (.2, .1, .07, .05):
            for rule in ('dklp', 'toom'):
                print(rule, 'one-sided', L, p, 0, run(L, p, 0, 4000, rule, 'one-sided', rng), flush=True)
    for p in (.05, .03, .02):
        for R in (10, 20, 40, 80, 120):
            r = [run(192, p, R, 6000, 'dklp', 'one-sided', rng) for _ in range(3)]
            print('dklp one-sided 192', p, R, r, flush=True)
    for p in (.05, .02):
        print('dklp symmetric 128', p, 60, run(128, p, 60, 4000, 'dklp', 'symmetric', rng), flush=True)
