"""Exact check of the small completions found by gsj_frame_check.py, on the data qubits only.
For a surviving frame X^a Z^b and a completion F built from the argmin, compute the code-space
part of F (G X^a Z^b G^dag) |m>, and its component orthogonal to |m>."""
import numpy as np
import gsj_frame_check as g

def ops1(G):
    X = np.array([[0, 1], [1, 0]], dtype=complex); Z = np.diag([1, -1]).astype(complex)
    return X, Z, G @ X @ G.conj().T

def apply(psi, n, U, i):
    psi = psi.reshape([2] * n)
    psi = np.moveaxis(np.tensordot(U, psi, axes=([1], [i])), 0, i)
    return psi.reshape(-1)

def setup(spec, G):
    code = g.Code(spec); n = code.n
    X, Z, K = ops1(G)
    def basis(shift):
        v = np.zeros(2 ** n, dtype=complex)
        for s in code.stab:
            w = int(s) ^ shift
            v[int(''.join(str((w >> i) & 1) for i in range(n)), 2)] += 1
        return v / np.linalg.norm(v)
    z0, z1 = basis(0), basis(code.all)
    def applyK(v):
        for i in range(n): v = apply(v, n, K, i)
        return v
    B = np.stack([z0, z1], 1)
    Kc = B.conj().T @ np.stack([applyK(z0), applyK(z1)], 1)
    w, V = np.linalg.eig(Kc); j = int(np.argmin(abs(w - 1)))
    m = B @ V[:, j]; m /= np.linalg.norm(m)
    return code, n, z0, z1, m

def wrong_amp(spec, G, a, b, fx, fz, cache={}):
    key = (id(spec), G.tobytes())
    if key not in cache: cache[key] = setup(spec, G)
    code, n, z0, z1, m = cache[key]
    X, Z, _ = ops1(G)
    v = m.copy()
    Gd = G.conj().T
    for i in range(n): v = apply(v, n, Gd, i)      # undo the final layer: G^dag |m>
    for i in range(n):
        if b[i]: v = apply(v, n, Z, i)
        if a[i]: v = apply(v, n, X, i)
    for i in range(n): v = apply(v, n, G, i)       # G X^a Z^b G^dag |m>
    for i in range(n):
        if (fz >> i) & 1: v = apply(v, n, Z, i)
        if (fx >> i) & 1: v = apply(v, n, X, i)
    c = np.vdot(z0, v) * z0 + np.vdot(z1, v) * z1
    good = np.vdot(m, c)
    return np.linalg.norm(c - good * m), abs(good)

def argmin_F(code, amask, bmask, proxy, lx, lz):
    xs = code.stab ^ amask ^ (code.all if lx else 0)
    if proxy:
        zs = code.stab ^ (amask ^ bmask) ^ (code.all if lz else 0)
        w = code.popcount(xs[:, None] | zs[None, :])
        i, j = np.unravel_index(np.argmin(w), w.shape); return int(xs[i]), int(zs[j]), int(w.min())
    zs = (code.stab ^ bmask ^ (code.all if lz else 0)) & ~amask
    w = code.popcount(xs[:, None] | (zs[None, :] & ~xs[:, None]))
    i, j = np.unravel_index(np.argmin(w), w.shape)
    return int(xs[i]), int(zs[j]) & ~int(xs[i]), int(w.min())

def check(spec, label, G, proxy, kmax):
    code = g.Code(spec)
    seen = set(); found = []
    for name, start, x, z in g.faults(spec):
        r = g.propagate(spec, start, x, z)
        if r is None or r in seen: continue
        seen.add(r)
        if code.completion(*r, proxy) > kmax: continue
        a, b = r
        amask = sum(bit << i for i, bit in enumerate(a)); bmask = sum(bit << i for i, bit in enumerate(b))
        for rep in (amask, amask ^ code.all):
            for lx, lz in [(1, 0), (0, 1), (1, 1)]:
                if proxy and (lx, lz) == (1, 1): continue
                fx, fz, wt = argmin_F(code, rep, bmask, proxy, lx, lz)
                if wt > kmax: continue
                wa, ga = wrong_amp(spec, G, a, b, fx, fz)
                if wa > 1e-9:
                    found.append((name, wt, round(wa, 4), round(ga, 4),
                                  [spec['data'][i] for i in range(code.n) if (fx >> i) & 1],
                                  [spec['data'][i] for i in range(code.n) if (fz >> i) & 1]))
    print(label, 'verified accepted wrong-logical completions with <=', kmax, 'extra faults:', len(found))
    for f in found[:6]: print('  ', f)

if __name__ == '__main__':
    T = np.diag([1, np.exp(1j * np.pi / 4)]); S = np.diag([1, 1j])
    check(g.D3, 'd=3 T', T, False, 1)
    check(g.D3, 'd=3 S', S, True, 1)
    check(g.D5, 'd=5 T', T, False, 3)
    check(g.D5, 'd=5 S', S, True, 3)
