"""Growing one classical bit into a plane protected by Toom's rule (Part 8 of the note).

Stage s has a torus of side 2^s. Every cell is copied to 2 x 2 cells, then 2 * 2^s rounds of the
majority of (self, north, east) follow. Every copy and every rule output is flipped with
probability p. The table has the probability that the final majority is wrong, divided by p.
Without the rounds of Toom's rule between the copies ("bare") the output is a noisy tree.
"""
import numpy as np

rng = np.random.default_rng(7)


def grow(top, p, runs, toom=True):
    a = rng.random((runs, 1, 1)) < p          # True = wrong, the first copy
    for s in range(1, top + 1):
        a = a.repeat(2, axis=1).repeat(2, axis=2)
        a = a ^ (rng.random(a.shape) < p)
        for _ in range(2 * 2 ** s if toom else 0):
            n, e = np.roll(a, -1, axis=1), np.roll(a, -1, axis=2)
            a = ((a & n) | (a & e) | (n & e)) ^ (rng.random(a.shape) < p)
    return (a.mean(axis=(1, 2)) >= 0.5).mean()


runs = 20000
print("wrong / p for sides 2, 4, 8, 16;", runs, "runs each")
for p in (0.002, 0.005, 0.01, 0.02, 0.05):
    row = [grow(t, p, runs) / p for t in (1, 2, 3, 4)]
    bare = grow(4, p, runs, toom=False) / p
    print(f"p = {p:5.3f}  " + "  ".join(f"{x:5.2f}" for x in row) + f"   bare, side 16: {bare:5.2f}")
