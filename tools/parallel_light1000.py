#!/usr/bin/env python3
"""Build and independently verify a direct interaction schedule for Light1000.

Feed the output of tools/export_light1000.lean on stdin. The result on stdout
contains all controlled one-site Pauli factors, with zero-based indices.
Each check has a dedicated group of controls carrying its repeated branch bit.
This tool does not schedule the preparation or measurement of those groups.

Example
  python3 tools/parallel_light1000.py 8 < Light1000.csv > clock8.csv

The edge colouring is constructive. Local exchanges to remove control-control
phases are a deterministic search. This program is outside the Lean proof.
"""
import argparse
import csv
from collections import Counter
from itertools import combinations
import random
import sys

N = 1000
R = 12
CLOCKS = (8, 16, 41, 47, 60, 66, 73, 82, 94, 110, 132, 164, 219, 328, 656)
HEADER = ('tick', 'check', 'control', 'site', 'pauli')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_table(handle):
    rows = list(csv.DictReader(handle))
    require(len(rows) == N, 'expected 1000 sites')
    table = []
    masks = []
    for i, row in enumerate(rows):
        require(int(row['site']) == i, 'sites out of order')
        x, z = int(row['x_mask']), int(row['z_mask'])
        require(0 < x < 2 ** R and 0 < z < 2 ** R, 'mask out of range')
        letters = ''.join('IXZY'[(x >> j & 1) + 2 * (z >> j & 1)] for j in range(R))
        require(all(row[f'check_{j}'] == letters[j] for j in range(R)), 'mask mismatch')
        require(7 <= (x | z).bit_count() <= 8, 'site load outside [7,8]')
        table.append(letters)
        masks += [x, z, x ^ z]
    require(len(set(masks + [0])) == 3001, 'syndrome collision')
    require([sum(row[j] != 'I' for row in table) for j in range(R)] == [648] + [656] * 11,
            'row weights changed')
    for j, k in combinations(range(R), 2):
        require(sum(row[j] != row[k] and 'I' not in (row[j], row[k]) for row in table) % 2 == 0,
                'noncommuting checks')
    return table


def allocation(depth):
    return [(w + depth - 1) // depth for w in [648] + [656] * 11]


def colour(table, depth, rng):
    """König edge colouring by alternating paths after splitting each star."""
    capacity = allocation(depth)
    wires = [[] for _ in range(sum(capacity))]
    owner = []
    for j in range(R):
        sites = [i for i in range(N) if table[i][j] != 'I']
        rng.shuffle(sites)
        for offset in range(capacity[j]):
            wires[len(owner)] = sites[offset::capacity[j]]
            owner.append(j)
    edges = [(i, a) for a, sites in enumerate(wires) for i in sites]
    rng.shuffle(edges)
    data, controls = [{} for _ in range(N)], [{} for _ in wires]
    clock = set(range(depth))
    for i, a in edges:
        free = clock.difference(controls[a])
        shared = free.difference(data[i])
        if shared:
            t = rng.choice(sorted(shared))
        else:
            # Swap two colours along the component beginning at i. It cannot
            # contain a, since a is missing the colour used to leave i.
            x = rng.choice(sorted(free))
            y = rng.choice(sorted(clock.difference(data[i])))
            path = []
            q = i
            while True:
                b = data[q].get(x)
                if b is None:
                    break
                path.append((q, b, x, y))
                q = controls[b].get(y)
                if q is None:
                    break
                path.append((q, b, y, x))
            for q, b, old, _ in path:
                del data[q][old], controls[b][old]
            for q, b, _, new in path:
                data[q][new] = b
                controls[b][new] = q
            t = x
        data[i][t] = a
        controls[a][t] = i
    return [{owner[a]: t for t, a in site.items()} for site in data]


PAIRS = list(combinations(range(R), 2))


def parity(table, i, site):
    """The 66 relative ordering signs at one site, packed into an integer."""
    row = table[i]
    return sum(1 << q for q, (j, k) in enumerate(PAIRS)
               if j in site and k in site and row[j] != row[k] and site[j] > site[k])


def remove_phases(table, ticks, rng):
    """Solve a binary system of independent, disjoint-site time exchanges."""
    signs = [parity(table, i, site) for i, site in enumerate(ticks)]
    target = 0
    for s in signs:
        target ^= s
    pivots, changes, used = {}, [], set()

    def reduce(v, path):
        while v and (q := v.bit_length() - 1) in pivots:
            row, delta = pivots[q]
            v, path = v ^ row, path ^ delta
        return v, path

    for _ in range(35000):
        i, h = rng.sample(range(N), 2)
        if i in used or h in used:
            continue
        u, v = ticks[i], ticks[h]
        sites = list(u.keys() & v.keys())
        rng.shuffle(sites)
        for j in sites:
            t, s = u[j], v[j]
            if t == s:
                continue
            # For full sites, a second row can trade the two ticks in reverse.
            k = next((l for l in u if u[l] == s), None)
            if k is None:
                if t in v.values():
                    continue
            elif v.get(k) != t:
                continue
            a, b = u.copy(), v.copy()
            a[j], b[j] = s, t
            if k is not None:
                a[k], b[k] = t, s
            delta = parity(table, i, a) ^ signs[i] ^ parity(table, h, b) ^ signs[h]
            x, path = reduce(delta, 1 << len(changes))
            if not x:
                continue
            changes.append((i, h, a, b))
            used.update((i, h))
            pivots[x.bit_length() - 1] = x, path
            break
        if len(changes) == len(PAIRS):
            break
    rem, path = reduce(target, 0)
    if rem:
        return False
    for q, (i, h, a, b) in enumerate(changes):
        if path >> q & 1:
            ticks[i], ticks[h] = a, b
    return True


def plan(table, depth):
    rng = random.Random(20261229 + depth)
    for _ in range(8):
        ticks = colour(table, depth, rng)
        if remove_phases(table, ticks, rng):
            break
    else:
        raise ValueError('no phase-free exchanges found')
    # Reassign identical branch copies within each check at each tick.
    count = Counter()
    capacities = allocation(depth)
    gates = []
    for i, site in enumerate(ticks):
        for j, t in sorted(site.items()):
            a = sum(capacities[:j]) + count[t, j]
            count[t, j] += 1
            gates.append((t, j, a, i, table[i][j]))
    return sorted(gates)


def verify(table, depth, gates):
    """Test the serialized gate list directly, independently of the search."""
    capacity = allocation(depth)
    needs = {(j, i) for i, row in enumerate(table) for j in range(R) if row[j] != 'I'}
    require(len(gates) == len(needs) == 7864, 'invalid gate count')
    require(len({(t, i) for t, _, _, i, _ in gates}) == len(gates), 'data collision')
    require(len({(t, a) for t, _, a, _, _ in gates}) == len(gates), 'control collision')
    require({(j, i) for _, j, _, i, _ in gates} == needs, 'wrong incidence list')
    times = {}
    for t, j, a, i, letter in gates:
        require(0 <= t < depth and letter == table[i][j], 'bad tick or Pauli')
        require(sum(capacity[:j]) <= a < sum(capacity[:j + 1]), 'wrong control owner')
        times[j, i] = t
    for j, k in PAIRS:
        crossings = sum(times[j, i] < times[k, i] for i, row in enumerate(table)
                        if row[j] != row[k] and row[j] != 'I' and row[k] != 'I')
        require(crossings % 2 == 0, f'phase on checks {j}, {k}')
    if depth in CLOCKS:
        require((sum(capacity) - 1) * depth < len(gates), 'control count is not minimal')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('depth', type=int, choices=CLOCKS)
    parser.add_argument('--check', metavar='CSV', help='verify an exported schedule')
    args = parser.parse_args()
    table = read_table(sys.stdin)
    if args.check:
        with open(args.check, newline='') as stream:
            reader = csv.reader(stream)
            require(tuple(next(reader)) == HEADER, 'column names differ')
            gates = [(int(t), int(j), int(a), int(i), letter) for t, j, a, i, letter in reader]
    else:
        gates = plan(table, args.depth)
    verify(table, args.depth, gates)
    if not args.check:
        writer = csv.writer(sys.stdout, lineterminator='\n')
        writer.writerow(HEADER)
        writer.writerows(gates)
    print(f'{len(gates)} interactions, {sum(allocation(args.depth))} controls, '
          f'{args.depth} ticks, zero residual crossing signs', file=sys.stderr)


if __name__ == '__main__':
    main()
