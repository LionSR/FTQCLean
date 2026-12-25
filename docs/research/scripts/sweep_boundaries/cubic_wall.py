"""Statement 36: a wall that climbs from one rough boundary to the other.

Cubic lattice of Supplementary Note 2 of arXiv:2004.07247: vertices in [0,L] x [0,L] x [0,H-1],
no qubits and no checks in the planes x = 0, L and y = 0, L. The full three-dimensional sweep rule
is simulated; the height model of the text is only compared with it.

A vertex with one marked edge (this exists only at a rough boundary) does nothing.

usage: python3 cubic_wall.py L H p tau seed
"""
import itertools
import random
import sys


class Lattice:
    def __init__(self, L, H):
        self.size = (L, L, H - 1)

    def inside(self, v):
        return all(0 <= v[i] <= self.size[i] for i in range(3))

    def cell(self, v, dirs):
        """Is the cell with the corner v and the directions dirs a qubit (2) or a check (1)?"""
        w = tuple(v[i] + (i in dirs) for i in range(3))
        if not (self.inside(v) and self.inside(w)):
            return False
        return all(i in dirs or v[i] not in (0, self.size[i]) for i in (0, 1))

    def edges(self, f):
        v, (i, j) = f
        for a, b in ((i, j), (j, i)):
            for s in (0, 1):
                w = list(v)
                w[b] += s
                if self.cell(tuple(w), (a,)):
                    yield (tuple(w), a)

    def syndrome(self, error):
        s = set()
        for f in error:
            for e in self.edges(f):
                s ^= {e}
        return s

    def sweep(self, error, om):
        """One application of the rule to all vertices at once."""
        s = self.syndrome(error)
        at = {}
        for (v, i) in s:
            w = list(v)
            w[i] += 1
            at.setdefault(v, []).append((i, 1))
            at.setdefault(tuple(w), []).append((i, -1))
        flips = set()
        for v, marks in at.items():
            if any(sg != om[i] for i, sg in marks):
                continue
            dirs = sorted(i for i, _ in marks)
            if len(dirs) == 2:
                flips ^= {self.face(v, dirs, om)}
            elif len(dirs) == 3:
                raise ValueError("three marked edges")
        assert all(self.cell(*f) for f in flips)
        return error ^ flips

    def face(self, v, dirs, om):
        w = tuple(v[i] - (i in dirs and om[i] < 0) for i in range(3))
        return (w, tuple(dirs))


def model(n, om, L):
    """The height model: the column x has the faces 0, ..., n[x] - 1."""
    out = list(n)
    for x in range(L):
        y = x - om[0]
        if not 0 <= y < L:  # the first column, at a rough boundary
            continue
        if om[1] > 0 and n[y] > n[x] and n[x] > 0:
            out[x] += 1
        if om[1] < 0 and n[y] < n[x] and n[x] < L:
            out[x] -= 1
    return out


def run(L, H, p, tau, seed):
    rng = random.Random(seed)
    lat = Lattice(L, H)
    z = H // 2
    n = [0] * L
    build = lambda n: {((x, y, z), (0, 1)) for x in range(L) for y in range(n[x])}
    error = set()
    schedule = list(itertools.product((1, -1), repeat=3))
    rng.shuffle(schedule)
    first_up = next(k for k, om in enumerate(schedule) if om[1] > 0)
    faults = 0
    for cycle in range(1, L + 1):
        for k, om in enumerate(schedule):
            for _ in range(tau):
                if k == first_up:
                    for x in range(L):
                        if n[x] < cycle and rng.random() < p:
                            error = error ^ {((x, n[x], z), (0, 1))}
                            n[x] += 1
                            faults += 1
                error = lat.sweep(error, om)
                n = model(n, om, L)
                assert error == build(n), "the height model is wrong"
    end = list(n)
    # The final decoder: no noise, all directions, L sweeps each, several times.
    for om in schedule * 3:
        for _ in range(2 * L):
            error = lat.sweep(error, om)
            n = model(n, om, L)
            assert error == build(n)
    syndrome = lat.syndrome(error)
    if syndrome:
        result = "syndrome left"
    else:
        result = "logical error" if error == build([L] * L) else "corrected"
    return end, faults, 8 * tau * L, result


if __name__ == "__main__":
    a = sys.argv[1:]
    print(run(int(a[0]), int(a[1]), float(a[2]), int(a[3]), int(a[4])))
