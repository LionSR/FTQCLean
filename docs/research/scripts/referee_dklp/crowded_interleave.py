"""Interleaved adversary for Lemma 1: spread clusters C_k (two copies of C_(k-1) joined at the
largest allowed index gap), with clusters of smaller classes inserted into the gaps greedily.
beta = 1, delta = 2|j - k| + 8.  The sets placed are linked and pairwise far, so they are the
clusters.  Prints the ratio #J / (4 M + 16 m / G)."""
import bisect
def spread(k, G):
    if k == 0: return [0]
    A = spread(k - 1, G); s = 2 ** (k - 1)
    D = (G * s * s - 8) // 2                  # 2D + 8 <= G s^2: the halves are joined
    return A + [x + A[-1] + D for x in A]
def run(G, K, fill_sizes):
    pts = []                                 # (index, cluster id)
    clusters = []
    C = spread(K, G); clusters.append(C); m = C[-1] + 1
    occupied = sorted((x, 0) for x in C)
    # try to insert small clusters (contiguous, size s) anywhere they are far from all others
    for s in fill_sizes:
        x = 0
        while x + s <= m:
            ok = True
            for cid, cl in enumerate(clusters):
                need = (G * min(s, len(cl)) ** 2 - 8) // 2 + 1
                i = bisect.bisect_left(cl, x - need + 1)
                if i < len(cl) and cl[i] < x + s - 1 + need: ok = False; break
            if ok:
                clusters.append(list(range(x, x + s)))
                for c in clusters: c.sort()
                x += s
            else: x += 1
    J = sum(len(c) for c in clusters); M = max(len(c) for c in clusters)
    rhs = 4 * M + 16 * m / G
    assert J < rhs
    return J / rhs, J, M, m, len(clusters)
for G in (16, 64):
    for K in range(1, 7):
        for fill in ([1], [2 ** K // 2, 2 ** K // 4, 4, 2, 1], [8, 4, 2, 1]):
            fill = [f for f in fill if f >= 1]
            r = run(G, K, fill)
            print(f"G={G} K={K} fill={fill}: ratio {r[0]:.3f}  J={r[1]} M={r[2]} m={r[3]} clusters={r[4]}")
