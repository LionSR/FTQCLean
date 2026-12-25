"""Referee's own rhombic dodecahedral lattice with boundaries (VBK 2004.07247, Sec. II.3).

Doubled coordinates: cubic vertex (x,y,z) -> (2x,2y,2z); cube centre (x/2,y/2,z/2) -> (x,y,z) odd.
VBK: cubic lattice vertices (x,y,z) in [0,L-1]x[0,L+1]x[0,L]; centres at odd (x,y,z) (doubled) with
x+y+z = 1 mod 4; edges from a centre to the vertices of its cube with 0<y<L+1, 0<z<L; delete the
cubic edges and the cubic vertices with y in {0,L+1} or z in {0,L}.
Faces: one per cubic edge e of the box (rhombus: the two ends of e and the centres of the two odd
cubes containing e).  variant 'A': only cubic edges with both centres present;
variant 'B': also cubic edges with one centre present (half faces on the x = 0, L-1 planes).
A face is kept if it has at least one lattice edge; its boundary is its set of lattice edges.
"""
import itertools

def build(L, variant='A'):
    X, Y, Z = 2 * (L - 1), 2 * (L + 1), 2 * L          # doubled box extents
    def inbox(p):
        return 0 <= p[0] <= X and 0 <= p[1] <= Y and 0 <= p[2] <= Z
    centres = set()
    for x in range(1, X, 2):
        for y in range(1, Y, 2):
            for z in range(1, Z, 2):
                if (x + y + z) % 4 == 1:
                    centres.add((x, y, z))
    def kept(v):  # cubic vertex kept?
        return inbox(v) and 0 < v[1] < Y and 0 < v[2] < Z
    edges = {}
    for c in centres:
        for s in itertools.product((-1, 1), repeat=3):
            v = (c[0] + s[0], c[1] + s[1], c[2] + s[2])
            if kept(v):
                edges[frozenset((c, v))] = len(edges)
    faces = []   # list of dicts: verts (present), edges (indices), cubic edge
    for x in range(0, X + 1, 2):
        for y in range(0, Y + 1, 2):
            for z in range(0, Z + 1, 2):
                v1 = (x, y, z)
                for d in range(3):
                    v2 = list(v1); v2[d] += 2; v2 = tuple(v2)
                    if not inbox(v2):
                        continue
                    m = [(a + b) // 2 for a, b in zip(v1, v2)]
                    o = [i for i in range(3) if i != d]
                    cs = []
                    for s1, s2 in itertools.product((-1, 1), repeat=2):
                        c = list(m); c[o[0]] += s1; c[o[1]] += s2; c = tuple(c)
                        if c in centres:
                            cs.append(c)
                    # exactly two of the four candidates have the right parity in Z^3
                    if variant == 'A' and len(cs) < 2:
                        continue
                    if len(cs) == 0:
                        continue
                    es = []
                    for c in cs:
                        for v in (v1, v2):
                            k = frozenset((c, v))
                            if k in edges:
                                es.append(edges[k])
                    if not es:
                        continue
                    verts = set(cs) | {v for v in (v1, v2) if kept(v)}
                    faces.append(dict(cube=(v1, v2), centres=cs, verts=verts, edges=frozenset(es)))
    verts = set(centres) | {v for e in edges for v in e if v not in centres}
    # adjacency
    adj = {v: [] for v in verts}
    for e in edges:
        a, b = tuple(e)
        adj[a].append(b); adj[b].append(a)
    return dict(L=L, centres=centres, edges=edges, faces=faces, verts=verts, adj=adj,
                ext=(X, Y, Z))

def cells(lat):
    """even cubes (centre doubled sum = 3 mod 4) in the box; cell = set of faces on its 12 edges."""
    X, Y, Z = lat['ext']
    byedge = {f['cube']: i for i, f in enumerate(lat['faces'])}
    out = []
    for x in range(1, X, 2):
        for y in range(1, Y, 2):
            for z in range(1, Z, 2):
                if (x + y + z) % 4 != 3:
                    continue
                fs = []
                for d in range(3):
                    o = [i for i in range(3) if i != d]
                    for s1, s2 in itertools.product((-1, 1), repeat=2):
                        v1 = [x, y, z]; v1[d] -= 1; v1[o[0]] += s1; v1[o[1]] += s2
                        v2 = list(v1); v2[d] += 2
                        k = (tuple(v1), tuple(v2))
                        if k in byedge:
                            fs.append(byedge[k])
                out.append(fs)
    return out
