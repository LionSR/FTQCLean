import adversary as A, rules
def deficiency(sets):
    match = {}
    def aug(i, seen):
        for h in sets[i]:
            if h in seen: continue
            seen.add(h)
            if h not in match or aug(match[h], seen):
                match[h] = i; return True
        return False
    return sum(1 for i in range(len(sets)) if not aug(i, set()))
def total_deficiency(I, z, key):
    errh = {(e, b) for e in range(I.m) if z >> e & 1 for b in (0, 1)}
    syn = A.relbd(I.n, I.ends, I.O, z); H = frozenset(); tot = 0
    while True:
        f, odd = I.odd_clusters(H, syn)
        if not odd: return tot
        k = {r: rules.keyfun(I, H, f, r, key) for r in odd}; mn = min(k.values())
        ch = [r for r in odd if k[r] == mn]
        tot += deficiency([sorted((I.grow(H, f, {r}) - H) & errh) for r in ch])
        H = I.grow(H, f, set(ch))
