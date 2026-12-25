"""Toom's rule on faces of Z^d with independent clocks: the excuses of a marked vertex.

Every face has a Poisson clock of rate 1. When it rings, the face (v; i, j) is flipped if both
edges (v, i) and (v, j) are marked. The initial errors are random faces in a box. For every vertex
that is marked at the time D the script goes back in time and checks the trace rules of the proof:

* coordinate trace for the direction k: a marked vertex whose coordinate k is not smaller;
* height trace: a marked vertex, with every step a strictly smaller sum of the coordinates.

usage: python3 async_trace.py d SIZE D DENSITY RUNS SEED
"""
import itertools
import random
import sys
from collections import Counter


def shift(v, i, s=1):
    return v[:i] + (v[i] + s,) + v[i + 1:]


def edges(v, i, j):
    return ((v, i), (v, j), (shift(v, j), i), (shift(v, i), j))


def degree(marks, v, d):
    return any((v, i) in marks or (shift(v, i, -1), i) in marks for i in range(d))


def run(d, size, time, density, rng):
    pairs = list(itertools.combinations(range(d), 2))
    vertices = list(itertools.product(range(size), repeat=d))
    marks = set()
    for v in vertices:
        for i, j in pairs:
            if rng.random() < density:
                marks ^= set(edges(v, i, j))
    # The coordinates of marks do not grow, so clocks in this larger box are enough.
    vertices = list(itertools.product(range(size + 1), repeat=d))
    count = len(vertices) * len(pairs)
    flips = []
    t = rng.expovariate(count)
    while t < time:
        v, (i, j) = rng.choice(vertices), rng.choice(pairs)
        if (v, i) in marks and (v, j) in marks:
            marks ^= set(edges(v, i, j))
            flips.append((v, i, j))
        t += rng.expovariate(count)
    ends = {v for (v, i) in marks} | {shift(v, i) for (v, i) in marks}
    coordinate = {(x, k): x for x in ends for k in range(d)}
    height = {x: x for x in ends}

    def down(x):
        """Go to a lower marked vertex at the same time as long as there is one."""
        moved = True
        while moved:
            moved = False
            for i in range(d):
                y = shift(x, i, -1)
                if (y, i) in marks:
                    x, moved = y, True
                    break
        return x

    height = {x: down(x) for x in ends}
    moves = Counter()
    for v, i, j in reversed(flips):
        marks ^= set(edges(v, i, j))  # the state before the flip
        assert (v, i) in marks and (v, j) in marks
        touched = {v, shift(v, i), shift(v, j), shift(shift(v, i), j)}
        for (x, k), y in coordinate.items():
            if y in touched and not degree(marks, y, d):
                assert y == shift(shift(v, i), j), "another vertex was new"
                z = shift(v, i) if k == i else shift(v, j)
                assert z[k] >= y[k] and degree(marks, z, d)
                coordinate[x, k] = z
                moves[x, k] += 1
        for x, y in height.items():
            if y in touched:
                if y != v:
                    # the vertex v behind y is marked at this time
                    y = v
                height[x] = down(y)
                assert degree(marks, height[x], d)
    for (x, k), y in coordinate.items():
        assert y[k] >= x[k] and degree(marks, y, d)
    for x, y in height.items():
        assert degree(marks, y, d)
    gains = [sum(x) - sum(height[x]) for x in ends]
    return len(flips), gains, [moves[x, k] for x in ends for k in range(d)]


if __name__ == "__main__":
    d, size = int(sys.argv[1]), int(sys.argv[2])
    time, density = float(sys.argv[3]), float(sys.argv[4])
    rng = random.Random(int(sys.argv[6]))
    gains, moves, flips = [], [], 0
    for _ in range(int(sys.argv[5])):
        f, g, m = run(d, size, time, density, rng)
        flips += f
        gains += g
        moves += m
    sites = int(sys.argv[5]) * (size + 1) ** d
    print("d", d, "D", time, "flips", flips, "marked at the end", len(gains), "of", sites,
          "| per vertex: P(marked, gain < g):",
          {g: round(sum(x < g for x in gains) / sites, 5) for g in (1, 2, 3, 4)},
          "| max steps", max(moves, default=0))
