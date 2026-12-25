"""Referee's independent check of Statement 36, step 1 (height model), and of the noise of step 2.
Cubic lattice of VBK Suppl. Note 2: vertices [0,L]x[0,L]x[0,H-1]; qubits on faces, checks on edges;
no faces and no edges lying in the planes x=0, x=L, y=0, y=L.
Rule (the reading of Statement 36): at v, let M = marked (syndrome) edges at v.  If every edge of M goes
forward (from v to v + w_i e_i) and |M| == 2, flip the face spanned by the two edges.  Otherwise nothing.
Optional variant 'single': a vertex with exactly one marked forward edge i flips a forward face
{i, j} (first j in order whose face exists and whose j-edge at v is missing), as in VBK Def. 1 when
the face has only one edge at v.
"""
import itertools, random, sys

def lattice(L, H):
    V = [(x, y, z) for x in range(L + 1) for y in range(L + 1) for z in range(H)]
    Vs = set(V)
    def inplane(pts):
        return any(all(p[0] == a for p in pts) for a in (0, L)) or any(all(p[1] == a for p in pts) for a in (0, L))
    E = set()
    for v in V:
        for i in range(3):
            u = list(v); u[i] += 1; u = tuple(u)
            if u in Vs and not inplane([v, u]):
                E.add((v, i))
    F = set()
    for v in V:
        for i, j in ((0, 1), (0, 2), (1, 2)):
            pts = [v]
            for d in (i, j):
                pass
            a = list(v); a[i] += 1; b = list(v); b[j] += 1; c = list(v); c[i] += 1; c[j] += 1
            pts = [v, tuple(a), tuple(b), tuple(c)]
            if all(p in Vs for p in pts) and not inplane(pts):
                F.add((v, i, j))
    return Vs, E, F

def face_edges(f, E):
    v, i, j = f
    a = list(v); a[i] += 1; b = list(v); b[j] += 1
    es = [(v, i), (v, j), (tuple(b), i), (tuple(a), j)]
    return [e for e in es if e in E]

def ends(e):
    v, i = e
    return (v, tuple(v[k] + (k == i) for k in range(3)))

def syndrome(err, E):
    s = set()
    for f in err:
        s ^= set(face_edges(f, E))
    return s

def step(err, w, E, F, single=False):
    s = syndrome(err, E)
    # marked edges at each vertex, with direction sign
    at = {}
    for (v, i) in s:
        u = list(v); u[i] += 1; u = tuple(u)
        at.setdefault(v, []).append((i, +1))
        at.setdefault(u, []).append((i, -1))
    flips = set()
    for v, M in at.items():
        if not all(sg == w[i] for i, sg in M):
            continue
        dirs = sorted(i for i, _ in M)
        cand = None
        if len(dirs) == 2:
            cand = [tuple(dirs)]
        elif len(dirs) == 1 and single:
            i = dirs[0]
            cand = [tuple(sorted((i, j))) for j in range(3) if j != i]
        if not cand:
            continue
        for (i, j) in cand:
            base = list(v)
            if w[i] < 0: base[i] -= 1
            if w[j] < 0: base[j] -= 1
            f = (tuple(base), i, j)
            if f in F and (len(dirs) == 2 or len([e for e in face_edges(f, E) if v in ends(e)]) == 1):
                flips ^= {f}
                break
    return err ^ flips

def wall(n, z0):
    return {((x, y, z0), 0, 1) for x in range(len(n)) for y in range(n[x])}

def read_heights(err, L, z0):
    """returns n if err has column form in plane z0, else None"""
    n = []
    for x in range(L):
        col = [((x, y, z0), 0, 1) in err for y in range(L)]
        k = sum(col)
        if col != [True] * k + [False] * (L - k):
            return None
        n.append(k)
    if err != wall(n, z0):
        return None
    return n

def predict(n, w, L):
    m = list(n)
    for x in range(L):
        xp = x - w[0]
        if not 0 <= xp < L:
            continue
        if w[1] == 1 and n[xp] > n[x] > 0:
            m[x] = n[x] + 1
        if w[1] == -1 and n[xp] < n[x] < L:
            m[x] = n[x] - 1
    return m

if __name__ == '__main__':
    rnd = random.Random(0)
    W8 = list(itertools.product((1, -1), repeat=3))
    tot = bad = 0
    for L, H in ((5, 4), (7, 5), (9, 6)):
        Vs, E, F = lattice(L, H)
        for trial in range(300):
            z0 = rnd.randrange(H)
            n = [rnd.randint(0, L) for _ in range(L)]
            if trial % 3 == 0:
                n = [rnd.choice([0, 1, L - 1, L]) for _ in range(L)]
            err = wall(n, z0)
            for t in range(12):
                w = rnd.choice(W8)
                new = step(err, w, E, F)
                got = read_heights(new, L, z0)
                tot += 1
                if got != predict(n, w, L):
                    bad += 1
                    if bad < 4:
                        print('MISMATCH', L, z0, n, w, got, predict(n, w, L))
                if got is None:
                    break
                n, err = got, new
    print('rounds compared', tot, 'mismatches', bad)
    # straight walls: syndrome and immobility
    L, H = 7, 4; Vs, E, F = lattice(L, H)
    for c in range(L + 1):
        err = wall([c] * L, 1)
        print('constant wall n =', c, 'syndrome edges', len(syndrome(err, E)),
              'moves under some direction:', any(step(err, w, E, F) != err for w in W8))
    # variant: single-edge vertices act -> the ends of the wall move?
    n = [3] * L; err = wall(n, 1)
    moved = [w for w in W8 if step(err, w, E, F, single=True) != err]
    print('single-edge variant: straight wall n=3 moves for directions', moved)
