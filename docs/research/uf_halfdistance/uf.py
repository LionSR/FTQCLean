# Union-Find decoder (Delfosse-Nickerson, arXiv:1709.06218, Algorithm 1) on a decoding graph with
# optional boundary nodes, for exhaustive tests of Theorem 1 (s Pauli errors corrected if 2s < d).
# growth = 'uniform' (Algorithm 1: every odd cluster grows by a half-edge per round) or
#          'weighted' (Sec. 5: only the odd cluster(s) of smallest boundary size grow in a round).
import itertools, sys
from collections import deque

class Graph:
    def __init__(self, nv, edges, boundary=()):
        self.nv = nv; self.edges = edges; self.boundary = set(boundary)
        self.adj = [[] for _ in range(nv)]
        for i, (a, b) in enumerate(edges):
            self.adj[a].append((b, i)); self.adj[b].append((a, i))

def syndrome(g, err):
    s = [0]*g.nv
    for e in err:
        a, b = g.edges[e]; s[a] ^= 1; s[b] ^= 1
    for b in g.boundary: s[b] = 0
    return s

def uf_decode(g, syn, growth='uniform', tie='all', erased=()):
    nv = g.nv; parent = list(range(nv))
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    par = syn[:]                    # parity at roots
    bnd = [1 if v in g.boundary else 0 for v in range(nv)]   # cluster touches a boundary node
    members = {v: [v] for v in range(nv)}
    support = [0]*len(g.edges)      # 0 none, 1 half, 2 full
    for e in erased:                # Theorem 1: erased edges start fully grown and fused
        support[e] = 2
    def odd(r): return par[r] == 1 and not bnd[r]
    def active_roots():
        # clusters are created only by syndrome vertices or by growth; a lone vertex without syndrome is not a cluster
        return [r for r in set(find(v) for v in range(nv) if syn[v]) if odd(r)]
    def boundary_size(r):
        return sum(1 for v in members[r] for (w, e) in g.adj[v] if support[e] < 2)
    def fuse(e):
        a, b = g.edges[e]; ra, rb = find(a), find(b)
        if ra != rb:
            if len(members[ra]) < len(members[rb]): ra, rb = rb, ra
            parent[rb] = ra; members[ra] += members.pop(rb); par[ra] ^= par[rb]; bnd[ra] |= bnd[rb]
    for e in erased: fuse(e)
    rounds = 0
    while True:
        roots = active_roots()
        if not roots: break
        if growth in ('weighted', 'size', 'bverts'):
            if growth == 'weighted': sizes = {r: boundary_size(r) for r in roots}
            elif growth == 'size': sizes = {r: len(members[r]) for r in roots}
            else: sizes = {r: sum(1 for v in members[r] if any(support[e] < 2 for (w, e) in g.adj[v]))
                           for r in roots}
            m = min(sizes.values())
            roots = [r for r in roots if sizes[r] == m]
            if tie == 'one': roots = [min(roots)]
        grow = {}
        for r in roots:
            for v in members[r]:
                for (w, e) in g.adj[v]:
                    if support[e] < 2 and find(w) != r or (support[e] < 2 and find(w) == r and False):
                        grow[e] = grow.get(e, 0) + 1
                    elif support[e] < 2 and find(w) == r:
                        grow[e] = grow.get(e, 0) + 1
        newfull = []
        for e, k in grow.items():
            old = support[e]; support[e] = min(2, support[e] + k)
            if old < 2 and support[e] == 2: newfull.append(e)
        for e in newfull:
            a, b = g.edges[e]; ra, rb = find(a), find(b)
            if ra != rb:
                if len(members[ra]) < len(members[rb]): ra, rb = rb, ra
                parent[rb] = ra; members[ra] += members.pop(rb); par[ra] ^= par[rb]; bnd[ra] |= bnd[rb]
        rounds += 1
        if rounds > 4*len(g.edges): raise RuntimeError('no termination')
    erasure = [e for e in range(len(g.edges)) if support[e] == 2]
    return peel(g, erasure, syn), erasure

def peel(g, erasure, syn):
    # spanning forest of the erasure, rooted at a boundary node when the component has one; peel leaves
    s = syn[:]; inE = set(erasure); seen = [False]*g.nv; corr = []
    adjE = [[] for _ in range(g.nv)]
    for e in erasure:
        a, b = g.edges[e]; adjE[a].append((b, e)); adjE[b].append((a, e))
    verts = sorted(set(v for e in erasure for v in g.edges[e]), key=lambda v: (v not in g.boundary, v))
    for root in verts:
        if seen[root]: continue
        # find a boundary node in this component to use as root
        comp = []; dq = deque([root]); seen_c = {root}
        while dq:
            x = dq.popleft(); comp.append(x)
            for (y, e) in adjE[x]:
                if y not in seen_c: seen_c.add(y); dq.append(y)
        broots = [x for x in comp if x in g.boundary]
        r0 = broots[0] if broots else root
        order = []; pe = {r0: None}; dq = deque([r0]); seen[r0] = True
        while dq:
            x = dq.popleft(); order.append(x)
            for (y, e) in adjE[x]:
                if not seen[y]:
                    if y in g.boundary and broots and y != r0:
                        # a second boundary node: treat as a separate root (no edge used)
                        pass
                    seen[y] = True; pe[y] = (x, e); dq.append(y)
        for x in reversed(order):
            if x == r0 or pe[x] is None: continue
            if s[x] and x not in g.boundary:
                p, e = pe[x]; corr.append(e); s[x] ^= 1; s[p] ^= 1
            elif x in g.boundary:
                pass
        # vertices still flagged (other than boundary) would mean failure of validation
    return corr

def toric(L):
    idx = lambda x, y: (y % L)*L + (x % L)
    edges = []; logical = []   # logical[e] = (crosses x-cut, crosses y-cut)
    for y in range(L):
        for x in range(L):
            edges.append((idx(x, y), idx(x+1, y))); logical.append((1 if x == L-1 else 0, 0))
            edges.append((idx(x, y), idx(x, y+1))); logical.append((0, 1 if y == L-1 else 0))
    return Graph(L*L, edges), logical

def planar(d):
    # vertices (x, y), x = 0..d-2, y = 0..d-1, plus boundary nodes BL, BR (rough boundaries)
    nx = d - 1; V = nx*d; BL, BR = V, V+1
    idx = lambda x, y: y*nx + x
    edges = []; logical = []
    for y in range(d):
        edges.append((BL, idx(0, y))); logical.append((1,))
        for x in range(nx-1): edges.append((idx(x, y), idx(x+1, y))); logical.append((0,))
        edges.append((idx(nx-1, y), BR)); logical.append((0,))
    for y in range(d-1):
        for x in range(nx): edges.append((idx(x, y), idx(x, y+1))); logical.append((0,))
    return Graph(V+2, edges, boundary=(BL, BR)), logical

def phenom(d, T=None):
    # planar code, T noisy syndrome rounds followed by one perfect round: layers t = 0..T.
    # space edges in every layer (data errors), time edges (t, t+1) for t < T (measurement errors).
    # logical: parity of BL edges over all layers.
    if T is None: T = d - 1
    nx = d - 1; per = nx*d; V = per*(T+1); BL, BR = V, V+1
    idx = lambda x, y, t: t*per + y*nx + x
    edges = []; logical = []
    for t in range(T+1):
        for y in range(d):
            edges.append((BL, idx(0, y, t))); logical.append((1,))
            for x in range(nx-1): edges.append((idx(x, y, t), idx(x+1, y, t))); logical.append((0,))
            edges.append((idx(nx-1, y, t), BR)); logical.append((0,))
        for y in range(d-1):
            for x in range(nx): edges.append((idx(x, y, t), idx(x, y+1, t))); logical.append((0,))
    for t in range(T):
        for y in range(d):
            for x in range(nx): edges.append((idx(x, y, t), idx(x, y, t+1))); logical.append((0,))
    return Graph(V+2, edges, boundary=(BL, BR)), logical

def is_logical(logical, chain):
    k = len(logical[0]); par = [0]*k
    for e in chain:
        for i in range(k): par[i] ^= logical[e][i]
    return any(par)

def check(g, logical, t, growth, tie='all', limit=None):
    fails = []; n = 0
    for w in range(1, t+1):
        for err in itertools.combinations(range(len(g.edges)), w):
            syn = syndrome(g, err)
            corr, er = uf_decode(g, syn, growth, tie)
            res = set(err) ^ set(corr)
            # validity: residual must have trivial syndrome
            assert not any(syndrome(g, res)), ('invalid correction', err)
            if is_logical(logical, res): fails.append(err)
            n += 1
            if limit and len(fails) >= limit: return n, fails
    return n, fails

if __name__ == '__main__':
    fam = sys.argv[1]; d = int(sys.argv[2]); growth = sys.argv[3]; tie = sys.argv[4] if len(sys.argv) > 4 else 'all'
    g, lg = toric(d) if fam == 'toric' else planar(d) if fam == 'planar' else phenom(d)
    t = (d - 1)//2
    n, f = check(g, lg, t, growth, tie, limit=5)
    print(f'{fam} d={d} growth={growth} tie={tie}: checked {n} errors of weight <= {t}; failures {len(f)}' + (f' e.g. {f[:3]}' if f else ''))
