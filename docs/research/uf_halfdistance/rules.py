# DN Sec. 5 weighted growth in the half-edge model: in each round only the odd clusters of minimal
# key grow (tie 'all'), or a single one of them, any one (tie 'one', explored adversarially).
import itertools, adversary as A

def keyfun(I, H, f, r, key):
    verts = [v for v in range(I.n) if f(v) == r]
    nodes = verts + [I.n + e for e in range(I.m) if f(I.n + e) == r]
    full = lambda e: (e, 0) in H and (e, 1) in H
    if key == 'size': return len(verts)
    if key == 'nodes': return len(nodes)
    if key == 'bedges':   # edges at the cluster's vertices that are not fully grown
        return sum(1 for e, (a, b) in enumerate(I.ends) for v in (a, b) if v in verts and not full(e))
    if key == 'bverts':   # vertices of the cluster with a not fully grown edge
        return sum(1 for v in verts if any(not full(e) for e, ab in enumerate(I.ends) if v in ab))
    if key == 'frontier': # half-edges the cluster would grow in this round
        return len(I.grow(H, f, {r}) - H)
    raise ValueError(key)

def outcomes(I, H0, syn, key, tie):
    seen = set(); finals = set(); stack = [H0]
    while stack:
        H = stack.pop()
        if H in seen: continue
        seen.add(H)
        f, odd = I.odd_clusters(H, syn)
        if not odd: finals.add(H); continue
        k = {r: keyfun(I, H, f, r, key) for r in odd}; mn = min(k.values())
        mins = [r for r in odd if k[r] == mn]
        if tie == 'all': choices = [mins]
        elif tie == 'one': choices = [[r] for r in mins]
        else: choices = [list(c) for k in range(1, len(mins) + 1) for c in itertools.combinations(mins, k)]
        for c in choices: stack.append(I.grow(H, f, set(c)))
    return finals

def failing(I, z, eps, key, tie):
    orig = I.outcomes
    I.outcomes = lambda H0, syn, mode: outcomes(I, H0, syn, key, tie)
    try: return I.failing(z, eps, 'x')
    finally: I.outcomes = orig
