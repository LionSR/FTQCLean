#!/usr/bin/env python3
"""Validate a pair of CSV files produced by export_readout.lean.

Usage
    python3 tools/check_readout.py sites.csv gates.csv

The check is independent of the Lean kernel proofs. It follows the ownership
of every repeated bit, starting from zero ancillas, through all CNOTs, data
gates and X readouts. A change to a tick, gate, sign, row or target is tested
against the physical and algebraic constraints of the circuit.
"""
import argparse
import csv
from collections import Counter
from itertools import combinations

N = 1000
R = 12


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sites(path):
    """Check the binary syndrome table and recover the requested gates."""
    masks, rows, touched = set(), Counter(), {}
    with open(path, newline='') as file:
        table = csv.DictReader(file)
        require(table.fieldnames == ['site', 'x_mask', 'z_mask'] +
                [f'check_{j}' for j in range(R)], 'wrong site header')
        for i, row in enumerate(table):
            require(int(row['site']) == i < N, 'wrong site index')
            x, z = int(row['x_mask']), int(row['z_mask'])
            for m in [x, z, x ^ z]:
                require(0 < m < 2 ** R and m not in masks, 'invalid or repeated syndrome')
                masks.add(m)
            require(7 <= (x | z).bit_count() <= 8, 'unbalanced site')
            for j in range(R):
                p = 'IXZY'[(x >> j & 1) + 2 * (z >> j & 1)]
                require(row[f'check_{j}'] == p, 'wrong Pauli letter in table')
                if p != 'I':
                    touched[j, i] = 'C' + p
                    rows[j] += 1
    require(len(masks) == 3000 and len(touched) == 7864, 'incomplete syndrome table')
    profile = [rows[j] for j in range(R)]
    if profile == [646] * 4 + [660] * 8:
        return touched, [74] * 4 + [76] * 8, 'overlap'
    require(profile == [648] + [656] * 11, 'unrecognized weight profile')
    return touched, [81] + [82] * 11, 'separate'


def verify(table_path, gate_path):
    requested, widths, mode = sites(table_path)
    count = sum(widths)
    owners = [j for j, w in enumerate(widths) for _ in range(w)]
    live, measured, prepared, times, busy = {}, set(), set(), {}, set()
    copies, loads = Counter(), Counter()
    last = -1

    def reserve(t, reg, i):
        require((t, reg, i) not in busy, f'collision at step {t} on {reg} wire {i}')
        busy.add((t, reg, i))

    with open(gate_path, newline='') as file:
        reader = csv.reader(file)
        require(next(reader) == ['step', 'gate', 'check', 'control', 'target_register', 'target'],
                'wrong gate header')
        for line, (step, gate, check, control, reg, target) in enumerate(reader, 2):
            t, j, i = int(step), int(check), int(target)
            require(last <= t <= 16 and 0 <= j < R, f'bad step or row on line {line}')
            last = t
            require(reg in ('ancilla', 'data'), 'unknown register')
            reserve(t, reg, i)
            if reg == 'ancilla':
                require(0 <= i < count and owners[i] == j, 'wrong target group')
            if t == 0:
                require(reg == 'ancilla' and gate == 'H' and not control, 'bad preparation')
                require(j not in prepared and i == owners.index(j), 'wrong seed')
                prepared.add(j)
                live[i] = j
            elif t == 16:
                require(reg == 'ancilla' and gate == 'MX' and not control, 'bad readout')
                require(live.get(i) == j, 'missing bit at readout')
                measured.add(i)
            else:
                c = int(control)
                require(live.get(c) == j, f'unavailable control on line {line}')
                reserve(t, 'ancilla', c)
                if reg == 'ancilla':
                    require(gate == 'CX' and i not in live, 'CNOT needs a fresh target')
                    live[i] = j
                    copies[t] += 1
                else:
                    require(requested.get((j, i)) == gate, 'incorrect controlled letter')
                    require((j, i) not in times, 'repeated Pauli incidence')
                    times[j, i] = t
                    loads[t] += 1
    require(len(prepared) == R and measured == set(range(count)), 'missing input or output')
    require(times.keys() == requested.keys(), 'missing interaction')
    for j, k in combinations(range(R), 2):
        both = [i for i in range(N) if (j, i) in times and (k, i) in times
                and requested[j, i] != requested[k, i]]
        require(len(both) % 2 == 0, f'noncommuting checks {j}, {k}')
        require(sum(times[j, i] < times[k, i] for i in both) % 2 == 0,
                f'residual crossing sign on rows {j}, {k}')
    require(sum(copies.values()) == count - R, 'wrong CNOT count')
    require(set(copies) == set(range(1, 8)), 'wrong fanout depth')
    require([loads[t] for t in range(1, 16)] ==
            [0] * 6 + [632 if mode == 'overlap' else 0] + [count] * 8, 'wrong load profile')
    return mode, count, sum(copies.values()), sum(loads.values())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('sites')
    parser.add_argument('gates')
    args = parser.parse_args()
    mode, count, copies, gates = verify(args.sites, args.gates)
    print(f'{mode}: {count} controls, {copies} CNOTs, {gates} data interactions, '
          f'{copies + gates} two-qubit gates in 15 layers, all checks passed')


if __name__ == '__main__':
    main()
