# GF(2) toolkit on int bitmasks, for stabilizer and classical code certificates.
import itertools

def popcount(x): return bin(x).count('1')

def parse_paulis(rows):
    """rows: list of strings like 'XIZY'. returns list of (x,z) masks, bit j = position j."""
    out = []
    for r in rows:
        x = z = 0
        for j, c in enumerate(r):
            if c in 'XY': x |= 1 << j
            if c in 'ZY': z |= 1 << j
            assert c in 'IXYZ', r
        out.append((x, z))
    return out

def to_str(n, r):
    x, z = r
    s = ''
    for j in range(n):
        a, b = (x >> j) & 1, (z >> j) & 1
        s += 'IXZY'[a + 2 * b]
    return s

def symp(a, b):
    return (popcount(a[1] & b[0]) + popcount(a[0] & b[1])) & 1

def vec(n, r):  # pack (x,z) into 2n-bit int
    return r[0] | (r[1] << n)

def unvec(n, v):
    m = (1 << n) - 1
    return (v & m, v >> n)

def rank(vs):
    basis = []  # list of (pivotbit, vec)
    for v in vs:
        for p, b in basis:
            if v >> p & 1: v ^= b
        if v:
            p = v.bit_length() - 1
            basis.append((p, v))
    return len(basis)

def in_span(vs, w):
    return rank(vs + [w]) == rank(vs)

def solve(rows, rhs_bits_list, nvars):
    """Solve A w = e for each target; rows: list of ints (each row a linear functional on nvars bits).
    rhs: list of ints, bit i = rhs of row i. Returns w or None."""
    m = len(rows)
    # augmented: row i: (row, bit i in identity)
    aug = [(rows[i], 1 << i) for i in range(m)]
    piv = []
    r = 0
    aug = list(aug)
    pivcols = []
    for col in range(nvars):
        sel = None
        for i in range(r, m):
            if aug[i][0] >> col & 1: sel = i; break
        if sel is None: continue
        aug[r], aug[sel] = aug[sel], aug[r]
        for i in range(m):
            if i != r and aug[i][0] >> col & 1:
                aug[i] = (aug[i][0] ^ aug[r][0], aug[i][1] ^ aug[r][1])
        pivcols.append(col); r += 1
    sols = []
    for rhs in rhs_bits_list:
        w = 0
        ok = True
        for i in range(m):
            # combination bits aug[i][1] applied to rhs
            val = popcount(aug[i][1] & rhs) & 1
            if i < r:
                if val: w |= 1 << pivcols[i]
            else:
                if val: ok = False
        sols.append(w if ok else None)
    return sols

def symp_functional(n, r):
    """functional f with f(w) = symp(r, w) on packed 2n-vector w = x | z<<n:
    symp(a,b) = a.z.b.x + a.x.b.z -> coefficients: on x-part a.z, on z-part a.x"""
    return r[1] | (r[0] << n)

def nullspace_symp(n, G):
    """basis of {w : symp(g,w)=0 for all g in G} as rows."""
    rows = [symp_functional(n, g) for g in G]
    # compute nullspace of matrix rows over 2n vars
    m = len(rows); nv = 2 * n
    aug = list(rows); pivcols = []; r = 0
    for col in range(nv):
        sel = None
        for i in range(r, m):
            if aug[i] >> col & 1: sel = i; break
        if sel is None: continue
        aug[r], aug[sel] = aug[sel], aug[r]
        for i in range(m):
            if i != r and aug[i] >> col & 1: aug[i] ^= aug[r]
        pivcols.append(col); r += 1
    free = [c for c in range(nv) if c not in pivcols]
    basis = []
    for f in free:
        w = 1 << f
        for i, pc in enumerate(pivcols):
            if aug[i] >> f & 1: w |= 1 << pc
        basis.append(w)
    return [unvec(n, b) for b in basis]

def logical_frame(n, G):
    """returns (LX, LZ) lists of k rows each, symplectic pairs, commuting with G."""
    N = nullspace_symp(n, G)
    Gv = [vec(n, g) for g in G]
    # reduce N modulo span G: pick elements not in span(G + chosen)
    cand = []
    cur = list(Gv)
    for w in N:
        if not in_span(cur, vec(n, w)):
            cand.append(w); cur.append(vec(n, w))
    LX, LZ = [], []
    cand = list(cand)
    while cand:
        a = cand.pop(0)
        idx = None
        for i, b in enumerate(cand):
            if symp(a, b): idx = i; break
        assert idx is not None, 'degenerate frame'
        b = cand.pop(idx)
        newc = []
        for c in cand:
            # make c commute with a and b
            if symp(c, b): c = (c[0] ^ a[0], c[1] ^ a[1])
            if symp(c, a): c = (c[0] ^ b[0], c[1] ^ b[1])
            newc.append(c)
        cand = newc
        LX.append(a); LZ.append(b)
    return LX, LZ

def dual_family(n, U):
    rows = [symp_functional(n, u) for u in U]
    sols = solve(rows, [1 << i for i in range(len(U))], 2 * n)
    assert all(s is not None for s in sols)
    W = [unvec(n, s) for s in sols]
    for i, u in enumerate(U):
        for j, w in enumerate(W):
            assert symp(u, w) == (1 if i == j else 0)
    return W

def paulis_of_weight(n, t):
    for supp in itertools.combinations(range(n), t):
        for letters in itertools.product((1, 2, 3), repeat=t):
            x = z = 0
            for j, l in zip(supp, letters):
                if l & 1: x |= 1 << j
                if l & 2: z |= 1 << j
            yield (x, z)

def stab_distance(n, G, L, maxd=12):
    """min weight of operator commuting with G, anticommuting with some L. Also min weight of nonzero stabilizer element."""
    U = G + L
    dist = None; dw = None; stabmin = None; sw = None
    for t in range(1, maxd + 1):
        for p in paulis_of_weight(n, t):
            if all(symp(g, p) == 0 for g in G):
                if any(symp(l, p) for l in L):
                    if dist is None: dist, dw = t, p
                else:
                    if stabmin is None: stabmin, sw = t, p
        if dist is not None: break
    return dist, dw, stabmin, sw

def nullspace(rows, n):
    """basis of {x in F2^n : r.x = 0 for all rows r}"""
    m = len(rows)
    aug = list(rows); pivcols = []; r = 0
    for col in range(n):
        sel = None
        for i in range(r, m):
            if aug[i] >> col & 1: sel = i; break
        if sel is None: continue
        aug[r], aug[sel] = aug[sel], aug[r]
        for i in range(m):
            if i != r and aug[i] >> col & 1: aug[i] ^= aug[r]
        pivcols.append(col); r += 1
    free = [c for c in range(n) if c not in pivcols]
    basis = []
    for f in free:
        w = 1 << f
        for i, pc in enumerate(pivcols):
            if aug[i] >> f & 1: w |= 1 << pc
        basis.append(w)
    return basis

def dot(a, b): return popcount(a & b) & 1

def row_basis(rows):
    """independent subset indices (greedy)"""
    sel = []; cur = []
    for i, r in enumerate(rows):
        if not in_span(cur, r):
            sel.append(i); cur.append(r)
    return sel

def rank_cert(rows, n):
    """sel (indices of independent rows), R rows with H_sel R^T = I"""
    sel = row_basis(rows)
    Hs = [rows[i] for i in sel]
    sols = solve(Hs, [1 << i for i in range(len(Hs))], n)
    assert all(s is not None for s in sols)
    for i, h in enumerate(Hs):
        for j, s in enumerate(sols):
            assert dot(h, s) == (1 if i == j else 0)
    return sel, sols

def css_frame(HX, HZ, n):
    """LX, LZ with HX LZ^T=0, HZ LX^T = 0, LX LZ^T = I"""
    # LX in ker HZ modulo rowspace HX ; LZ in ker HX modulo rowspace HZ
    KX = nullspace(HZ, n)  # candidates for X logicals
    KZ = nullspace(HX, n)
    # choose complement of rowspace(HX) in KX
    cur = [h for h in HX]
    cX = []
    for v in KX:
        if not in_span(cur, v): cX.append(v); cur.append(v)
    cur = [h for h in HZ]
    cZ = []
    for v in KZ:
        if not in_span(cur, v): cZ.append(v); cur.append(v)
    k = len(cX); assert k == len(cZ)
    # make pairing identity: M_ij = cX_i . cZ_j invertible; LZ = M^{-1} combos
    # solve: find LZ_j in span cZ with cX_i . LZ_j = delta
    # write LZ_j = sum_t a_jt cZ_t ; need M a_j = e_j
    M = [sum(dot(cX[i], cZ[t]) << t for t in range(k)) for i in range(k)]
    sols = solve(M, [1 << j for j in range(k)], k)
    LZ = []
    for a in sols:
        assert a is not None
        v = 0
        for t in range(k):
            if a >> t & 1: v ^= cZ[t]
        LZ.append(v)
    for i in range(k):
        for j in range(k):
            assert dot(cX[i], LZ[j]) == (1 if i == j else 0)
    return cX, LZ

def bin_min_logical(H, L, n, maxd=12):
    """min weight x with H x = 0 and L x != 0"""
    for t in range(1, maxd + 1):
        for supp in itertools.combinations(range(n), t):
            x = 0
            for j in supp: x |= 1 << j
            if all(dot(h, x) == 0 for h in H) and any(dot(l, x) for l in L):
                return t, x
    return None, None
