"""Adversarial tests of Lemma 1 (crowded-walk lemma) of dklp_measurement_free_next.md.

Configuration: indices J in {0..m-1}, map c : J -> points, each point used by at most beta indices.
The adversary takes delta(x, y) = min over preimages of 2|j-k| + 8, the largest value allowed by (i)
(larger delta makes sets far more easily, so this is the worst case for given c).  Clusters are
computed by merging two sets while they are not far (g(s) = G s^2); the result is a decomposition
into linked, pairwise far sets.  Checks #J < 4 beta M + 16 beta m / G, M the largest cluster."""
import random, sys, math

def clusters(pre, G):
    """pre: list of sorted index lists (preimages of each point).  Returns cluster sizes."""
    n = len(pre)
    # distance between points
    def d(a, b):
        A, B = pre[a], pre[b]; i = j = 0; best = 10**18
        while i < len(A) and j < len(B):
            best = min(best, abs(A[i] - B[j])); 
            if A[i] < B[j]: i += 1
            else: j += 1
        return 2 * best + 8
    # points sorted by first index; for speed compute distances only for pairs within a window
    cl = [[a] for a in range(n)]
    changed = True
    while changed:
        changed = False
        k = len(cl)
        for a in range(k):
            for b in range(a + 1, k):
                gmin = G * min(len(cl[a]), len(cl[b])) ** 2
                if any(d(x, y) <= gmin for x in cl[a] for y in cl[b]):
                    cl[a] += cl[b]; del cl[b]; changed = True; break
            if changed: break
    return [len(c) for c in cl]

def place(sizes, G, beta):
    """(The placed clusters are linked: neighbouring points have delta = 10 <= G.)
    Place clusters (point counts `sizes`) greedily along the index line; each point uses beta
    consecutive indices.  Each new cluster starts at the first index far from all earlier ones."""
    pre = []; spans = []   # spans: (first, last, size)
    x = 0
    for s in sizes:
        start = x
        for (f, l, s2) in spans:
            need = (G * min(s, s2) ** 2 - 8) // 2 + 1      # |j-k| >= need gives 2|j-k|+8 > G min^2
            start = max(start, l + need)
        idx = start
        for _ in range(s):
            pre.append(list(range(idx, idx + beta))); idx += beta
        spans.append((start, idx - 1, s)); x = idx
    m = x
    return pre, m

def ratio(pre, m, G, beta, sizes=None, verify=False):
    sz = clusters(pre, G) if verify else sizes
    M = max(sz); J = sum(len(p) for p in pre)
    rhs = 4 * beta * M + 16 * beta * m / G
    assert J < rhs, (J, rhs)
    return J / rhs, M, J, m

def ruler(I, count):
    """class of position k = number of trailing zeros of k in base 4, capped at I; size 2^(i+1)-1
    (largest of the class), or 2^i (smallest), chosen below."""
    out = []
    for k in range(1, count + 1):
        i = 0
        while k % 4 ** (i + 1) == 0 and i < I: i += 1
        out.append(i)
    return out

if __name__ == "__main__":
    rnd = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
    best = 0
    for G in (16, 64, 256):
        for beta in (1, 2, 3):
            # (A) one cluster per class, increasing / decreasing / tops at 2^I
            for I in range(0, 6):
                for top in ('full', 'pow'):
                    sizes = [2 ** (i + 1) - 1 for i in range(I)] + \
                        [2 ** (I + 1) - 1 if top == 'full' else 2 ** I]
                    for order in (sizes, sizes[::-1]):
                        r = ratio(*place(order, G, beta), G, beta, order)[0]; best = max(best, r)
                        print(f"A G={G} b={beta} I={I} {top}: ratio {r:.3f}") if r > .6 else None
            # (B) ruler patterns, many clusters
            for I in range(0, 4):
                for cnt in (16, 64, 200):
                    for mode in ('full', 'pow'):
                        cls = ruler(I, cnt)
                        sizes = [(2 ** (i + 1) - 1) if mode == 'full' else 2 ** i for i in cls]
                        if sum(sizes) > 400: continue
                        r = ratio(*place(sizes, G, beta), G, beta, sizes)[0]; best = max(best, r)
    print("structured: best ratio", round(best, 4))
    # (C) random hill climbing on size sequences
    bestC = 0
    for trial in range(int(sys.argv[2]) if len(sys.argv) > 2 else 200):
        G = rnd.choice((16, 32, 64)); beta = rnd.choice((1, 2))
        sizes = [rnd.choice((1, 1, 2, 3, 4, 7, 8, 15)) for _ in range(rnd.randint(1, 12))]
        cur = ratio(*place(sizes, G, beta), G, beta, sizes)[0]
        for it in range(60):
            s2 = sizes[:]
            op = rnd.random()
            if op < .4: s2[rnd.randrange(len(s2))] = rnd.choice((1, 2, 3, 4, 7, 8, 15, 16, 31))
            elif op < .7: s2.insert(rnd.randrange(len(s2) + 1), rnd.choice((1, 2, 3, 4, 7, 8)))
            elif len(s2) > 1: del s2[rnd.randrange(len(s2))]
            if sum(s2) * beta > 300: continue
            r = ratio(*place(s2, G, beta), G, beta, s2)[0]
            if r >= cur: cur, sizes = r, s2
        bestC = max(bestC, cur)
    print("hill climbing: best ratio", round(bestC, 4))
    # (D) verify the placement really is the cluster decomposition, on small cases
    for trial in range(30):
        G = rnd.choice((16, 32)); beta = rnd.choice((1, 2))
        sizes = [rnd.choice((1, 2, 3, 4, 7)) for _ in range(rnd.randint(1, 6))]
        pre, m = place(sizes, G, beta)
        assert sorted(clusters(pre, G)) == sorted(sizes), (sizes,)
    print("placement = cluster decomposition on 30 small cases")
