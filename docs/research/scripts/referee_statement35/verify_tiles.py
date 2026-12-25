"""Check the author's exported tiles with the referee's own lattice (lat.py) and rule (sweep.py).
1. XOR of all tiles == sheet S (referee's definition).
2. Author's condition: for family k, base = all families < k, any subset of family k: frozen.
3. Process condition (stronger, what Step 2 actually produces): at each vertex v, any set T of tiles
   touching v such that each tile of family k in T has every tile of family < k touching v whose cell
   is within `R` cells (Chebyshev, in cell units) also in T.  Frozen?
4. Geometry: tile sizes, and the max cell distance between tiles that touch a common vertex.
"""
import sys, json, itertools
from lat import build
from sweep import Sweep
from sheet import sheet

def load(L, fn):
    lat = build(L, 'A')
    idx = {tuple(map(tuple, (sorted(f['cube'])))): i for i, f in enumerate(lat['faces'])}
    data = json.load(open(fn))
    return lat, idx, data

def check(L, fn, R=2):
    lat, idx, data = load(L, fn)
    S = sheet(lat)
    res = {}
    for wk, d in data.items():
        w = tuple(int(c) for c in wk.strip('()').split(','))
        if d is None:
            res[wk] = 'no tiles'; continue
        sw = Sweep(lat, w)
        fams = [[(tuple(t['cell']), frozenset(idx[tuple(map(tuple, f))] for f in t['faces'])) for t in fam]
                for fam in d['families']]
        tot = set()
        for fam in fams:
            for _, t in fam:
                tot ^= t
        ok_sheet = tot == S
        # per-vertex codes
        def code(fs, v):
            s = set()
            for fi in fs:
                s ^= {e for e in lat['faces'][fi]['edges'] if v in sw.E[e]}
            return frozenset(s)
        def act(v, s):
            return bool(s) and s <= sw.pos[v] and s in sw.table[v]
        tiles = [(k, cell, t) for k, fam in enumerate(fams) for cell, t in fam]
        touch = {}
        for ti, (k, cell, t) in enumerate(tiles):
            for fi in t:
                for v in lat['faces'][fi]['verts']:
                    touch.setdefault(v, set()).add(ti)
        K = 8.0
        def cdist(a, b):
            return max(abs(a[0] - b[0]), abs(a[1] - b[1])) / K
        auth_ok = True; proc_ok = True; maxd = 0; nconf = 0
        for v, ts in touch.items():
            ts = sorted(ts)
            codes = {ti: code(tiles[ti][2], v) for ti in ts}
            for a in ts:
                for b in ts:
                    maxd = max(maxd, cdist(tiles[a][1], tiles[b][1]))
            # author's condition
            for k in range(len(fams)):
                base = frozenset()
                for ti in ts:
                    if tiles[ti][0] < k:
                        base ^= codes[ti]
                cur = [ti for ti in ts if tiles[ti][0] == k]
                for r in range(len(cur) + 1):
                    for sub in itertools.combinations(cur, r):
                        s = set(base)
                        for ti in sub:
                            s ^= codes[ti]
                        if act(v, frozenset(s)):
                            auth_ok = False
            # process condition
            for r in range(len(ts) + 1):
                for sub in itertools.combinations(ts, r):
                    ss = set(sub)
                    good = all(tj in ss for ti in sub for tj in ts
                               if tiles[tj][0] < tiles[ti][0] and cdist(tiles[ti][1], tiles[tj][1]) <= R)
                    if not good:
                        continue
                    nconf += 1
                    s = set()
                    for ti in sub:
                        s ^= codes[ti]
                    if act(v, frozenset(s)):
                        proc_ok = False
        res[wk] = dict(sheet=ok_sheet, author_condition=auth_ok, process_condition=proc_ok,
                       max_cell_dist_at_vertex=maxd, max_size=max(len(t) for _, _, t in tiles),
                       ntiles=[len(f) for f in fams], local_configs=nconf)
    return res

if __name__ == '__main__':
    L = int(sys.argv[1])
    for k, v in check(L, sys.argv[2] if len(sys.argv)>2 else f"tiles_{L}.json").items():
        print(L, k, v, flush=True)
