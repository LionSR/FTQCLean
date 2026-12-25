# For adversarial schedules (any nonempty set of odd clusters per round), the minimum number of
# double takes (a half-edge grown by two clusters in one round) over failing schedules.
# Also: do failing schedules with a single double take per vertex exist?
import sys, itertools, random, adversary as A

def runs(I, syn):
    # yields (final H, number of double takes, max double takes at one vertex)
    best = {}
    stack = [(frozenset(), 0, ())]
    while stack:
        H, k, vs = stack.pop()
        key = (H, k, vs)
        if key in best: continue
        best[key] = 1
        f, odd = I.odd_clusters(H, syn)
        if not odd: yield H, k, vs; continue
        for r in range(1, len(odd) + 1):
            for c in itertools.combinations(odd, r):
                gs = [I.grow(H, f, {x}) - H for x in c]
                dbl = [h for i in range(len(gs)) for j in range(i) for h in gs[i] & gs[j]]
                if k + len(dbl) > 3: continue
                nv = tuple(sorted(vs + tuple(I.ends[e][b] for (e, b) in dbl)))
                stack.append((I.grow(H, f, set(c)), k + len(dbl), nv))

def fails(I, z, H):
    # reuse I.failing on a single final H
    orig = I.outcomes
    I.outcomes = lambda H0, syn, mode: {H}
    try: return I.failing(z, (), 'x') is not None
    finally: I.outcomes = orig

def study(I, label):
    out = {}
    for s in range(1, (I.d - 1) // 2 + 1):
        for P in itertools.combinations(range(I.m), s):
            z = sum(1 << e for e in P); syn = A.relbd(I.n, I.ends, I.O, z)
            for H, k, vs in runs(I, syn):
                if fails(I, z, H):
                    pv = max([vs.count(v) for v in set(vs)] or [0])
                    if k not in out or out[k][1] > pv: out[k] = (P, pv)
    print(label, 'd', I.d, {k: v for k, v in sorted(out.items())})

if __name__ == '__main__':
    for L in (5, 7):
        study(A.Inst(L, [(i, (i + 1) % L) for i in range(L)], [], []), f'ring{L}')
    for k in (4, 6):
        study(A.Inst(k + 2, [(i, i + 1) for i in range(k + 1)], [0, k + 1], []), f'line{k}')
