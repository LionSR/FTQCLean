# Counterexample to Theorem 1 for DN Section 5 weighted growth ("always growing the cluster with
# the smallest boundary size", boundary = boundary vertices, ties: grow every minimal cluster).
# Ring of length 11 (S = 0, d = 11); erasure: edges 4 = (4,5) and 6 = (6,7) (t = 2);
# errors on edges 1, 3, 7, 9 (s = 4); t + 2s = 10 < 11.
import adversary as A, rules, sdr_lib as Ls
L = 11; I = A.Inst(L, [(i, (i + 1) % L) for i in range(L)], [], [])
eps = (4, 6); P = [1, 3, 7, 9]; z = sum(1 << e for e in P)
syn = A.relbd(I.n, I.ends, I.O, z)
print('d =', I.d, ' syndrome vertices', [v for v in range(L) if syn >> v & 1], ' t + 2s =', len(eps) + 2 * len(P))
H = frozenset((e, b) for e in eps for b in (0, 1)); rnd = 0
errh = {(e, b) for e in P for b in (0, 1)}
while True:
    f, odd = I.odd_clusters(H, syn)
    if not odd: break
    rnd += 1
    k = {r: rules.keyfun(I, H, f, r, 'bverts') for r in odd}; mn = min(k.values())
    ch = [r for r in odd if k[r] == mn]
    vs = lambda r: [v for v in range(L) if f(v) == r]
    news = [sorted((I.grow(H, f, {r}) - H) & errh) for r in ch]
    print(f'round {rnd}: odd clusters (boundary vertices)', {tuple(vs(r)): k[r] for r in odd},
          'grow', [vs(r) for r in ch], 'new error halves', news, 'deficiency', Ls.deficiency(news))
    H = I.grow(H, f, set(ch))
full = [e for e in range(L) if (e, 0) in H and (e, 1) in H]
print('fully grown edges', full, '-> the whole ring' if len(full) == L else '')
print('fails:', rules.failing(I, z, eps, 'bverts', 'all') is not None,
      '| uniform fails:', I.failing(z, eps, 'uniform') is not None,
      '| grow-one fails:', rules.failing(I, z, eps, 'bverts', 'one') is not None)
