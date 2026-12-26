"""Statement 37: planar errors with separated corners are periodic under a cycle of all directions.

The full three-dimensional rule of cubic_wall.py is used.

usage: python3 tiles.py invariance TAU ORDERS   (all shapes of the proof and one loop in the bulk)
       python3 tiles.py noise TAU P SEED        (the noise of the proof; use a large P)
"""
import itertools
import random
import sys

from cubic_wall import Lattice

DIRS = list(itertools.product((1, -1), repeat=3))


def cycle(lat, error, order, tau):
    for om in order:
        for _ in range(tau):
            error = lat.sweep(error, om)
    return error


def shapes(L, W, z):
    """The errors E_0, E_1, ...: tiles of side W, row by row from the corner (0, 0)."""
    cuts = [k * W for k in range(L // W)] + [L]
    error = set()
    yield frozenset(error)
    for y0, y1 in zip(cuts, cuts[1:]):
        for x0, x1 in zip(cuts, cuts[1:]):
            error |= {((x, y, z), (0, 1)) for x in range(x0, x1) for y in range(y0, y1)}
            yield frozenset(error)


def invariance(tau, orders):
    W = 4 * tau + 1
    L, z = 3 * W + 2, 1
    lat = Lattice(L, 3)
    rng = random.Random(1)
    moved = 0
    tests = [set(e) for e in shapes(L, W, z)]
    tests.append({((x, y, z), (0, 1)) for x in range(W, 2 * W) for y in range(W, 2 * W)})
    for _ in range(orders):
        order = rng.sample(DIRS, 8)
        for e in tests:
            e1 = cycle(lat, e, order, tau)
            assert cycle(lat, e1, order, tau) == e1, "not periodic"
            moved += e1 != e
    print("periodic after one cycle:", len(tests), "shapes,", orders, "orders; changed in the first",
          "cycle:", moved)


def noise(tau, p, seed):
    W = 4 * tau + 1
    L, z = 2 * W + 1, 1
    lat = Lattice(L, 3)
    rng = random.Random(seed)
    order = rng.sample(DIRS, 8)
    targets = [cycle(lat, set(e), order, tau) for e in shapes(L, W, z)]
    error, k, cycles, largest = set(), 0, 0, 0
    while k + 1 < len(targets):
        cycles += 1
        difference = targets[k + 1] ^ targets[k]
        largest = max(largest, len(difference))
        if all(rng.random() < p for _ in difference):
            error = error ^ difference
            k += 1
        error = cycle(lat, error, order, tau)
        assert error == targets[k]
    for om in DIRS * 2:
        for _ in range(2 * L):
            error = lat.sweep(error, om)
    print("L =", L, "cycles:", cycles, "largest set:", largest, "syndrome:",
          len(lat.syndrome(error)), "faces:", len(error), "of", L * L)


if __name__ == "__main__":
    if sys.argv[1] == "invariance":
        invariance(int(sys.argv[2]), int(sys.argv[3]))
    else:
        noise(int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]))
