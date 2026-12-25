# Union-find growth in the half-edge model of FTQCLean.Binary.UnionFind (nodes: vertices and edge
# midpoints; half-edge (e, b) joins endOf (e, b) to the midpoint of e). An ADVERSARY chooses, in each
# round, any nonempty subset of the odd clusters to grow (each chosen cluster grows every half-edge at
# its nodes, as in `grow`). Uniform growth (Algorithm 1) and every "weighted" rule of DN Sec. 5 are
# special cases. Success criterion as in UnionFind.uf_corrects: every correction supported in the
# grown erasure with the measured syndrome differs from the error by an element of S.
import itertools, random, sys
from functools import lru_cache

def relbd(n, ends, O, mask):
    s = 0
    for e, (a, b) in enumerate(ends):
        if mask >> e & 1: s ^= (1 << a) ^ (1 << b)
    for o in O: s &= ~(1 << o)
    return s

def span(vecs):
    basis = []                      # reduced F2 basis (list of ints)
    for v in vecs:
        for b in basis: v = min(v, v ^ b)
        if v: basis.append(v)
    return basis

def inspan(basis, v):
    for b in basis: v = min(v, v ^ b)
    return v == 0

def relcycles(n, ends, O):
    m = len(ends)
    # kernel of relbd over F2: brute force over a basis via Gaussian elimination on columns
    cols = [relbd(n, ends, O, 1 << e) for e in range(m)]
    basis = []; piv = []            # nullspace by elimination
    rows = [(cols[e], 1 << e) for e in range(m)]
    red = []
    for c, tag in rows:
        for (rc, rt) in red:
            if c ^ rc < c: c ^= rc; tag ^= rt
        if c: red.append((c, tag)); red.sort(reverse=True)
        else: basis.append(tag)
    return span(basis)

def all_in(basis):
    out = [0]
    for b in basis: out += [x ^ b for x in out]
    return out

class Inst:
    def __init__(self, n, ends, O, S):
        self.n, self.ends, self.O, self.m = n, ends, set(O), len(ends)
        self.S = span(S)
        Z = all_in(relcycles(n, ends, O))
        logical = [bin(z).count('1') for z in Z if z and not inspan(self.S, z)]
        self.d = min(logical) if logical else None

    def comps(self, H):
        # union-find on nodes: vertex v -> v, midpoint e -> n + e
        par = list(range(self.n + self.m))
        def f(x):
            while par[x] != x: par[x] = par[par[x]]; x = par[x]
            return x
        for (e, b) in H:
            v = self.ends[e][b]; par[f(v)] = f(self.n + e)
        return f

    def odd_clusters(self, H, syn):
        f = self.comps(H)
        cl = {}
        for v in range(self.n):
            r = f(v); c = cl.setdefault(r, [0, False])
            if syn >> v & 1: c[0] ^= 1
            if v in self.O: c[1] = True
        return f, [r for r, (p, o) in cl.items() if p and not o]

    def grow(self, H, f, roots):
        new = set(H)
        for e, (a, b) in enumerate(self.ends):
            for side, v in ((0, a), (1, b)):
                if (e, side) in H: continue
                if f(v) in roots or f(self.n + e) in roots and (e, 1 - side) in H:
                    new.add((e, side))
        return frozenset(new)

    def outcomes(self, H0, syn, mode):
        # mode: 'adv' all nonempty subsets; 'uniform'
        seen = {}; finals = set(); stack = [H0]
        while stack:
            H = stack.pop()
            if H in seen: continue
            seen[H] = 1
            f, odd = self.odd_clusters(H, syn)
            if not odd: finals.add(H); continue
            if mode == 'uniform': choices = [odd]
            elif mode == 'adv1': choices = [[r] for r in odd]     # one cluster per round, any
            else:
                choices = [c for k in range(1, len(odd) + 1) for c in itertools.combinations(odd, k)]
            for c in choices: stack.append(self.grow(H, f, set(c)))
        return finals

    def failing(self, z, eps, mode):
        syn = relbd(self.n, self.ends, self.O, z)
        H0 = frozenset((e, b) for e in eps for b in (0, 1))
        for H in self.outcomes(H0, syn, mode):
            F = 0
            for e in range(self.m):
                if (e, 0) in H and (e, 1) in H: F |= 1 << e
            # a correction c0 supported in F with relbd = syn: solve over subsets of F
            sub = [1 << e for e in range(self.m) if F >> e & 1]
            # relative cycles in F and a particular solution, by elimination
            red = []; c0 = None; kern = []
            target = syn
            rows = [(relbd(self.n, self.ends, self.O, v), v) for v in sub]
            for c, tag in rows:
                for (rc, rt) in red:
                    if c ^ rc < c: c ^= rc; tag ^= rt
                if c: red.append((c, tag)); red.sort(reverse=True)
                else: kern.append(tag)
            t, tag = target, 0
            for (rc, rt) in red:
                if t ^ rc < t: t ^= rc; tag ^= rt
            assert t == 0, 'no correction in the grown erasure'
            res = z ^ tag
            if not inspan(self.S, res): return H
            if any(not inspan(self.S, k) for k in kern): return H
        return None

def random_inst(rng):
    import os; NMAX = int(os.environ.get("NMAX", 8)); MMAX = int(os.environ.get("MMAX", 13))
    n = rng.randint(3, NMAX); m = rng.randint(n, min(MMAX, n * (n - 1) // 2 + 3))
    ends = []
    for _ in range(m):
        a = rng.randrange(n); b = rng.randrange(n)
        while b == a: b = rng.randrange(n)
        ends.append((a, b))
    O = rng.sample(range(n), rng.randint(0, 2))
    Z = all_in(relcycles(n, ends, O))
    S = [z for z in Z if z and rng.random() < 0.3] if rng.random() < 0.7 else []
    return Inst(n, ends, O, S)

if __name__ == '__main__':
    seed = int(sys.argv[1]); N = int(sys.argv[2]); mixed = len(sys.argv) > 3
    rng = random.Random(seed); stats = [0, 0]
    for it in range(N):
        I = random_inst(rng)
        if I.d is None or I.d < 3: continue
        stats[0] += 1
        for s in range((I.d - 1) // 2 + 1):
            ts = range(0, I.d - 2 * s) if mixed else [0]
            for t in ts:
                for eps in itertools.combinations(range(I.m), t):
                    rest = [e for e in range(I.m) if e not in eps]
                    for P in itertools.combinations(rest, s):
                        for sub in itertools.product((0, 1), repeat=t):
                            z = sum(1 << e for e in P) + sum(1 << eps[i] for i in range(t) if sub[i])
                            stats[1] += 1
                            H = I.failing(z, eps, 'adv')
                            if H is not None:
                                print('FAIL', dict(n=I.n, ends=I.ends, O=sorted(I.O), S=I.S, d=I.d,
                                      z=z, eps=eps, uniform_fails=I.failing(z, eps, 'uniform') is not None))
                                sys.exit(0)
    print('seed', seed, 'instances', stats[0], 'cases', stats[1], 'no failure')
