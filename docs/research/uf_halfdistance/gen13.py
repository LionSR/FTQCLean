# Generate the Lean data (half-edge sets, component labels, parent maps) for the 13-ring run.
import adversary as A, rules
from collections import deque
L = 13; I = A.Inst(L, [(i, (i + 1) % L) for i in range(L)], [], [])
P = [0, 1, 3, 6, 8, 9]; z = sum(1 << e for e in P); syn = A.relbd(I.n, I.ends, I.O, z)
H = frozenset(); states = [H]; chosen = []
while True:
    f, odd = I.odd_clusters(H, syn)
    if not odd: break
    kv = {r: rules.keyfun(I, H, f, r, 'bverts') for r in odd}; mn = min(kv.values())
    ch = [r for r in odd if kv[r] == mn]
    chosen.append(sorted(min(v for v in range(L) if f(v) == r) for r in ch))
    H = I.grow(H, f, set(ch)); states.append(H)
def node(x): return f'.inl {x}' if x < L else f'.inr {x - L}'
def lab(H):
    adj = {x: [] for x in range(2 * L)}
    for (e, b) in H:
        v = I.ends[e][b]; adj[v].append(L + e); adj[L + e].append(v)
    lbl = {}; par = {}; depth = 0
    for root in range(2 * L):
        if root in lbl: continue
        lbl[root] = root; par[root] = root; q = deque([(root, 0)])
        while q:
            x, dd = q.popleft(); depth = max(depth, dd)
            for y in adj[x]:
                if y not in lbl: lbl[y] = root; par[y] = x; q.append((y, dd + 1))
    return lbl, par, depth
for k, H in enumerate(states[:-1]):
    lbl, par, depth = lab(H)
    hs = ', '.join(f'({e}, {"true" if b else "false"})' for (e, b) in sorted(H))
    print(f'-- state {k}: |H| = {len(H)}; next round grows the clusters of {chosen[k]}')
    print(f'H{k} := {{{hs}}}')
    print('  ℓ := Sum.elim ![' + ', '.join(str(lbl[x]) for x in range(L)) + '] ![' + ', '.join(str(lbl[x]) for x in range(L, 2 * L)) + ']')
    print('  par := Sum.elim ![' + ', '.join(node(par[x]) for x in range(L)) + ']\n    ![' + ', '.join(node(par[x]) for x in range(L, 2 * L)) + ']')
    print(f'  n := {depth}')
print('final full:', len(states[-1]) == 2 * L)
