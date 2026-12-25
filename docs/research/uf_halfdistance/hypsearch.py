# Random graphs (n vertices, m edges, up to 2 open vertices); S = a random subspace of codimension
# 1 or 2 in the relative cycle space, which makes d larger. Keep instances with d >= 5.
# All errors of weight s with 2s < d; rule = rules.py (key, tie), or 'adv'.
import sys, random, itertools, adversary as A, rules
key, tie, seed, N = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
nmin, nmax = int(sys.argv[5]), int(sys.argv[6])
rng = random.Random(seed); ni = nc = 0
for it in range(N):
    n = rng.randint(nmin, nmax); m = rng.randint(n + 1, n + n // 2 + 2)
    ends = []
    for _ in range(m):
        a = rng.randrange(n); b = rng.randrange(n)
        while b == a: b = rng.randrange(n)
        ends.append((a, b))
    O = rng.sample(range(n), rng.randint(0, 2))
    Zb = A.relcycles(n, ends, O)
    if len(Zb) < 2 or len(Zb) > 12: continue
    # random subspace of codimension c: kernel of c random functionals on the cycle space
    c = rng.choice([1, 1, 2]); fs = [rng.getrandbits(m) for _ in range(c)]
    Z = A.all_in(Zb)
    S = [z for z in Z if all(bin(z & f).count('1') % 2 == 0 for f in fs)]
    I = A.Inst(n, ends, O, S)
    if I.d is None or I.d < 5: continue
    ni += 1
    for s in range(2, (I.d - 1) // 2 + 1):
        for P in itertools.combinations(range(m), s):
            z = sum(1 << e for e in P); nc += 1
            bad = (I.failing(z, (), key) if key in ('adv', 'adv1') else rules.failing(I, z, (), key, tie))
            if bad is not None:
                print('FAIL', key, tie, dict(n=n, ends=ends, O=sorted(O), S=I.S, d=I.d, z=z, edges=P))
                sys.exit()
print(key, tie, 'seed', seed, 'instances(d>=5)', ni, 'cases', nc, 'no failure')
