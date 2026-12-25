# Hill climbing on rings of length L (S = 0, d = L), weighted growth (key, tie 'all'), errors of
# weight s = half - k: maximise the number of fully grown edges in the largest final cluster;
# a value of L means the whole ring is erased (failure possible).
import sys, random, adversary as A, rules

def grown(I, z, key):
    syn = A.relbd(I.n, I.ends, I.O, z); H = frozenset()
    while True:
        f, odd = I.odd_clusters(H, syn)
        if not odd: break
        kv = {r: rules.keyfun(I, H, f, r, key) for r in odd}; mn = min(kv.values())
        H = I.grow(H, f, {r for r in odd if kv[r] == mn})
    full = [e for e in range(I.m) if (e, 0) in H and (e, 1) in H]
    # largest run of consecutive full edges on the ring
    if len(full) == I.m: return I.m
    best = cur = 0
    for e in list(range(I.m)) * 2:
        cur = cur + 1 if e in full else 0; best = max(best, min(cur, I.m))
    return best

key, k, seed, restarts = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
rng = random.Random(seed)
for L in range(int(sys.argv[5]), int(sys.argv[6]) + 1, 2):
    I = A.Inst.__new__(A.Inst); I.n, I.ends, I.O, I.m = L, [(i, (i + 1) % L) for i in range(L)], set(), L
    s = (L - 1) // 2 - k; best_all = (0, None)
    for r in range(restarts):
        P = set(rng.sample(range(L), s)); val = grown(I, sum(1 << e for e in P), key)
        for step in range(400):
            Q = set(P); out = rng.choice(sorted(Q)); Q.remove(out)
            Q.add(rng.choice([e for e in range(L) if e not in Q]))
            v = grown(I, sum(1 << e for e in Q), key)
            if v >= val: P, val = Q, v
            if val == L: break
        if val > best_all[0]: best_all = (val, sorted(P))
        if val == L: break
    print(key, f'L = {L}, s = half - {k} = {s}: largest fully grown run', best_all[0], 'of', L, best_all[1], flush=True)
