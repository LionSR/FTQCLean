# Under a growth rule, does every round admit distinct representatives: an injective choice, for
# each growing cluster, of a new error half-edge that the cluster grows in this round?
# (With such a choice the radius proof of Theorem 1 goes through.)
import sys, random, itertools, adversary as A, rules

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

def has_sdr(sets):
    match = {}
    def aug(i, seen):
        for h in sets[i]:
            if h in seen: continue
            seen.add(h)
            if h not in match or aug(match[h], seen):
                match[h] = i; return True
        return False
    return all(aug(i, set()) for i in range(len(sets)))

key, seed, N = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed); rounds = bad = dt = 0; ex = None; hist = {}; ex2 = None
for it in range(N):
    n = rng.randint(4, 12); m = rng.randint(n, n + n // 2 + 3)
    ends = []
    for _ in range(m):
        a = rng.randrange(n); b = rng.randrange(n)
        while b == a: b = rng.randrange(n)
        ends.append((a, b))
    O = rng.sample(range(n), rng.randint(0, 2))
    I = A.Inst.__new__(A.Inst); I.n, I.ends, I.O, I.m = n, ends, set(O), m
    for s in (2, 3, 4):
        for _ in range(8):
            P = rng.sample(range(m), s); z = sum(1 << e for e in P)
            errh = {(e, b) for e in P for b in (0, 1)}
            syn = A.relbd(n, ends, O, z); H = frozenset(); tot = 0
            while True:
                f, odd = I.odd_clusters(H, syn)
                if not odd: break
                if key == 'uniform': ch = odd
                else:
                    k = {r: rules.keyfun(I, H, f, r, key) for r in odd}; mn = min(k.values())
                    ch = [r for r in odd if k[r] == mn]
                gs = [(I.grow(H, f, {r}) - H) & errh for r in ch]
                rounds += 1
                allg = [I.grow(H, f, {r}) - H for r in ch]
                if any(allg[i] & allg[j] for i in range(len(ch)) for j in range(i)): dt += 1
                if not has_sdr([sorted(g) for g in gs]):
                    bad += 1
                    if ex is None: ex = dict(n=n, ends=ends, O=O, P=P)
                tot += deficiency([sorted(g) for g in gs])
                H = I.grow(H, f, set(ch))
            hist[tot] = hist.get(tot, 0) + 1
            if tot >= 2 and ex2 is None: ex2 = dict(n=n, ends=ends, O=O, P=P, tot=tot)
print(key, 'total deficiency per run', dict(sorted(hist.items())), 'example >= 2:', ex2)
print(key, 'rounds', rounds, 'with double take', dt, 'without distinct representatives', bad, ex)
