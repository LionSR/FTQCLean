import itertools, sys
from collections import Counter, defaultdict
from lat import build
from sweep import Sweep

DIRS = list(itertools.product((-1, 1), repeat=3))

def bad_vertices(sw):
    """vertices violating the trailing-vertex condition: a local syndrome pattern in the span of
    the face restrictions at v, nonempty, in the future of v, with no phi."""
    lat = sw.lat; E = sw.E
    bad = []
    for v in lat['verts']:
        gens = [frozenset(e for e in lat['faces'][fi]['edges'] if v in E[e]) for fi in sw.vfaces[v]]
        span = {frozenset()}
        for g in gens:
            span |= {s ^ g for s in span}
        for s in span:
            if s and s <= sw.pos[v] and s not in sw.table[v]:
                bad.append(v); break
    return bad

def classify(v, ext):
    X, Y, Z = ext
    tags = []
    if v[0] <= 1: tags.append('x-')
    if v[0] >= X - 1: tags.append('x+')
    if v[1] <= 3: tags.append('y-')
    if v[1] >= Y - 3: tags.append('y+')
    if v[2] <= 3: tags.append('z-')
    if v[2] >= Z - 3: tags.append('z+')
    return ''.join(tags) or 'bulk'

if __name__ == '__main__':
    L = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    lat = build(L, 'A')
    for w in DIRS:
        sw = Sweep(lat, w)
        b = bad_vertices(sw)
        print(w, Counter(classify(v, lat['ext']) for v in b))
