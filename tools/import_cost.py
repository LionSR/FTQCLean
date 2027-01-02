#!/usr/bin/env python3
"""Rank the modules of FTQCLean by how much of the library an edit to them rebuilds.

For every module the script counts its transitive dependents (the modules that import it,
directly or not; the root `FTQCLean` is not counted) and the commits of the last month that
touched its file (`git log --follow`, so commits made before a rename count). The product of
the two estimates how many module rebuilds the edits of that month caused. See
`docs/build_cost_imports.md`.

    tools/import_cost.py [--since '1 month ago'] [--top 30] [--min-dependents 100]
    tools/import_cost.py --cut IMPORTER IMPORTED [--cut ...]   # what removing imports frees
    tools/import_cost.py --edges MODULE                         # which import edges carry MODULE

The history must not be shallow past the window (`git fetch --shallow-since=...` otherwise).
It reads only the `import` lines of the sources; nothing is built.
"""
import argparse
import collections
import concurrent.futures
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
IMPORT = re.compile(r'^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S.*)$')


def read_graph():
    mods = {}
    for dp, _, fs in os.walk(os.path.join(ROOT, 'FTQCLean')):
        for f in fs:
            if f.endswith('.lean'):
                rel = os.path.relpath(os.path.join(dp, f), ROOT)
                mods[rel[:-5].replace(os.sep, '.')] = rel
    imports, lines = {}, {}
    for m, p in mods.items():
        with open(os.path.join(ROOT, p), encoding='utf8') as fh:
            txt = fh.read()
        lines[m] = txt.count('\n')
        ims = []
        for line in txt.splitlines():
            mm = IMPORT.match(line)
            if mm:
                ims += [i for i in mm.group(1).split() if not i.startswith('--')]
        imports[m] = [i for i in ims if i in mods]
    return mods, imports, lines


def importers_of(imports):
    rev = collections.defaultdict(set)
    for m, ims in imports.items():
        for i in ims:
            rev[i].add(m)
    return rev


def dependents(rev, target, skip=frozenset()):
    """The modules that reach `target`, ignoring the import edges in `skip`."""
    seen, stack = set(), [target]
    while stack:
        m = stack.pop()
        for d in rev[m]:
            if (d, m) not in skip and d not in seen:
                seen.add(d)
                stack.append(d)
    return seen


def all_dependent_counts(imports, rev):
    order, seen = [], set()
    for root in imports:
        if root in seen:
            continue
        seen.add(root)
        stack = [(root, iter(imports[root]))]
        while stack:
            n, it = stack[-1]
            nxt = next((x for x in it if x not in seen), None)
            if nxt is None:
                order.append(n)
                stack.pop()
            else:
                seen.add(nxt)
                stack.append((nxt, iter(imports[nxt])))
    idx = {m: k for k, m in enumerate(order)}
    bits = {}
    for m in reversed(order):
        b = 0
        for d in rev[m]:
            b |= bits[d] | (1 << idx[d])
        bits[m] = b
    return {m: bin(b).count('1') for m, b in bits.items()}


def commits(path, since):
    out = subprocess.run(['git', '-C', ROOT, '-c', 'diff.renameLimit=10000', 'log', '--follow',
                          '--no-merges', '--format=%h', f'--since={since}', '--', path],
                         capture_output=True, text=True, check=True).stdout
    return len(out.split())


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument('--since', default='1 month ago')
    ap.add_argument('--top', type=int, default=30)
    ap.add_argument('--min-dependents', type=int, default=100,
                    help='count commits only for modules with at least this many dependents')
    ap.add_argument('--cut', nargs=2, action='append', metavar=('IMPORTER', 'IMPORTED'))
    ap.add_argument('--edges', metavar='MODULE')
    ap.add_argument('--jobs', type=int, default=4)
    a = ap.parse_args()
    mods, imports, lines = read_graph()
    imports.pop('FTQCLean', None)
    for ims in imports.values():
        if 'FTQCLean' in ims:
            ims.remove('FTQCLean')
    rev = importers_of(imports)

    if a.cut:
        skip = frozenset((x, y) for x, y in a.cut)
        for _, y in a.cut:
            before, after = dependents(rev, y), dependents(rev, y, skip)
            print(f'{y}: {len(before)} dependents, {len(after)} without the cut '
                  f'({len(before) - len(after)} freed)')
        return

    if a.edges:
        base = dependents(rev, a.edges)
        counts = all_dependent_counts(imports, rev)
        rows = []
        for j in [a.edges] + [m for m in base if counts[m] >= 200]:
            for i in rev[j]:
                freed = len(base) - len(dependents(rev, a.edges, frozenset({(i, j)})))
                if freed:
                    rows.append((freed, i, j))
        print(f'{a.edges}: {len(base)} dependents')
        for freed, i, j in sorted(rows, reverse=True)[:a.top]:
            print(f'{freed:6d}  {i} -> {j}')
        return

    counts = all_dependent_counts(imports, rev)
    cand = [m for m in imports if counts[m] >= a.min_dependents]
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
        touched = dict(zip(cand, ex.map(lambda m: commits(mods[m], a.since), cand)))
    rows = sorted(cand, key=lambda m: -counts[m] * touched[m])[:a.top]
    print('| rank | module | lines | direct importers | transitive dependents | commits | product |')
    print('|---:|---|---:|---:|---:|---:|---:|')
    for k, m in enumerate(rows, 1):
        print(f'| {k} | `{m}` | {lines[m]} | {len(rev[m])} | {counts[m]} | {touched[m]} | '
              f'{counts[m] * touched[m]:,} |')


if __name__ == '__main__':
    sys.exit(main())
