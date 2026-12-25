# Number of double takes per run under weighted rules (tie 'all'); report runs with >= 2.
import sys, random, adversary as A, rules
key, seed, N = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed); hist = {}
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
        for _ in range(10):
            P = rng.sample(range(m), s); z = sum(1 << e for e in P)
            syn = A.relbd(n, ends, O, z); H = frozenset(); c = 0
            while True:
                f, odd = I.odd_clusters(H, syn)
                if not odd: break
                k = {r: rules.keyfun(I, H, f, r, key) for r in odd}; mn = min(k.values())
                ch = [r for r in odd if k[r] == mn]
                gs = [I.grow(H, f, {r}) - H for r in ch]
                c += sum(len(gs[i] & gs[j]) for i in range(len(gs)) for j in range(i))
                H = I.grow(H, f, set(ch))
            hist[c] = hist.get(c, 0) + 1
            if c >= 2 and hist[c] <= 1: print('run with', c, 'double takes', dict(n=n, ends=ends, O=O, P=P))
print(key, 'histogram of double takes per run', dict(sorted(hist.items())))
