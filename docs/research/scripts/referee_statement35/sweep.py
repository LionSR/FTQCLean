"""Sweep rule (VBK Definition 1) on the referee's lattice.
v trailing for sigma iff sigma|v nonempty and every edge of sigma|v goes to the future of v.
phi(v): a subset of the faces at v that are in the future of v (v <= every vertex of the face,
<= = causal order by increasing omega.h along lattice paths) with [d phi]|v = sigma|v.
If several exist: smallest, then lexicographically first; if none: do nothing.
"""
import itertools
from lat import build

def dot(w, p):
    return w[0] * p[0] + w[1] * p[1] + w[2] * p[2]

class Sweep:
    def __init__(self, lat, w):
        self.lat, self.w = lat, w
        E = {i: tuple(e) for e, i in lat['edges'].items()}
        self.E = E
        adj = lat['adj']
        self.vedges = {v: [] for v in lat['verts']}
        for i, (a, b) in E.items():
            self.vedges[a].append(i); self.vedges[b].append(i)
        def reach(v, u):  # increasing path v -> u
            hu = dot(w, u)
            st = [v]; seen = {v}
            while st:
                x = st.pop()
                if x == u:
                    return True
                for y in adj[x]:
                    if dot(w, y) > dot(w, x) and dot(w, y) <= hu and y not in seen:
                        seen.add(y); st.append(y)
            return False
        self.future_faces = {v: [] for v in lat['verts']}
        self.vfaces = {v: [] for v in lat['verts']}
        for fi, f in enumerate(lat['faces']):
            for v in f['verts']:
                self.vfaces[v].append(fi)
            for v in f['verts']:
                if all(u == v or reach(v, u) for u in f['verts']):
                    self.future_faces[v].append(fi)
        self.pos = {v: frozenset(i for i in self.vedges[v] if dot(w, [b - a for a, b in zip(v, [p for p in E[i] if p != v][0])]) > 0)
                    for v in lat['verts']}
        # precompute solution table per vertex: map frozenset(sigma|v) -> phi
        self.table = {}
        for v in lat['verts']:
            ff = self.future_faces[v]
            tab = {}
            for r in range(1, len(ff) + 1):
                for sub in itertools.combinations(ff, r):
                    s = set()
                    for fi in sub:
                        s ^= {e for e in lat['faces'][fi]['edges'] if v in E[e]}
                    s = frozenset(s)
                    if s and s not in tab:
                        tab[s] = sub
            self.table[v] = tab

    def syndrome(self, err):
        s = set()
        for fi in err:
            s ^= self.lat['faces'][fi]['edges']
        return s

    def flips(self, synd):
        """faces flipped by one application of the rule at all vertices"""
        out = set()
        touched = {v for e in synd for v in self.E[e]}
        for v in touched:
            sv = frozenset(e for e in self.vedges[v] if e in synd)
            if sv and sv <= self.pos[v]:
                phi = self.table[v].get(sv)
                if phi:
                    out ^= set(phi)
        return out

    def active(self, synd):
        """vertices that are trailing and have a solution"""
        act = []
        touched = {v for e in synd for v in self.E[e]}
        for v in touched:
            sv = frozenset(e for e in self.vedges[v] if e in synd)
            if sv and sv <= self.pos[v] and sv in self.table[v]:
                act.append(v)
        return act

    def step(self, err):
        return err ^ self.flips(self.syndrome(err))
