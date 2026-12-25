# Count rounds in which two chosen odd clusters grow the same half-edge (a "double take"),
# under the weighted rules with tie 'all', on random graphs and all syndromes of small weight.
import sys, random, itertools, adversary as A, rules
key, seed, N = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
rng = random.Random(seed); runs = dt = 0
for it in range(N):
    n = rng.randint(4, 12); m = rng.randint(n, n + n // 2 + 3)
    ends = []
    for _ in range(m):
        a = rng.randrange(n); b = rng.randrange(n)
        while b == a: b = rng.randrange(n)
        ends.append((a, b))
    O = rng.sample(range(n), rng.randint(0, 2))
    I = A.Inst.__new__(A.Inst); I.n, I.ends, I.O, I.m = n, ends, set(O), m
    for s in (2, 3):
        for _ in range(20):
            P = rng.sample(range(m), s); z = sum(1 << e for e in P)
            syn = A.relbd(n, ends, O, z); H = frozenset(); runs += 1
            while True:
                f, odd = I.odd_clusters(H, syn)
                if not odd: break
                k = {r: rules.keyfun(I, H, f, r, key) for r in odd}; mn = min(k.values())
                ch = [r for r in odd if k[r] == mn]
                gs = [I.grow(H, f, {r}) - H for r in ch]
                if any(gs[i] & gs[j] for i in range(len(gs)) for j in range(i)):
                    dt += 1
                    if dt <= 2: print('double take', dict(n=n, ends=ends, O=O, z=z, P=P))
                    break
                H = I.grow(H, f, set(ch))
print(key, 'runs', runs, 'runs with a double take', dt)
