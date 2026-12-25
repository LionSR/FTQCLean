# Deficiency per final cluster: each round's deficiency is split over the groups of growing
# clusters that share new error half-edges, and charged to the cluster those groups end up in.
import adversary as A, rules, sdr_lib as L

def comp_deficiency(I, z, eps, key):
    errh = {(e, b) for e in range(I.m) if z >> e & 1 and e not in eps for b in (0, 1)}
    syn = A.relbd(I.n, I.ends, I.O, z); H = frozenset((e, b) for e in eps for b in (0, 1))
    acc = []                     # list of (node, deficiency) charges
    while True:
        f, odd = I.odd_clusters(H, syn)
        if not odd: break
        k = {r: rules.keyfun(I, H, f, r, key) for r in odd}; mn = min(k.values())
        ch = [r for r in odd if k[r] == mn]
        news = {r: (I.grow(H, f, {r}) - H) & errh for r in ch}
        # groups: clusters linked by shared new error halves
        par = {r: r for r in ch}
        def fd(x):
            while par[x] != x: x = par[x]
            return x
        for a in ch:
            for b in ch:
                if a < b and news[a] & news[b]: par[fd(a)] = fd(b)
        groups = {}
        for r in ch: groups.setdefault(fd(r), []).append(r)
        for g in groups.values():
            dk = L.deficiency([sorted(news[r]) for r in g])
            if dk: acc.append((g[0], dk))
        H = I.grow(H, f, set(ch))
    f = I.comps(H)
    per = {}
    for node, dk in acc: per[f(node)] = per.get(f(node), 0) + dk
    return max(per.values() or [0]), sum(per.values())
