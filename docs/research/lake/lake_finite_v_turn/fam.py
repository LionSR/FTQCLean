import math
def pattern(n, l, c):
    op = [1]
    for _ in range(l):
        op = op * (n - 1) + [0] * max(1, int(round(c * len(op))))
    return op
def inf_run(pat):
    E = set(i for i, b in enumerate(pat) if b); t = 0; rec = 0
    while True:
        A = sorted(e for e in E | {x + 1 for x in E} if (e in E) != ((e - 1) in E))
        if not A: return t, rec
        fl = set(); moves = {}
        for i, x in enumerate(A):
            dl = x - A[i-1] if i > 0 else None; dr = A[i+1] - x if i + 1 < len(A) else None
            if dr is not None and (dl is None or dr < dl): fl.add(x); moves[x] = 1
            elif dl is not None and (dr is None or dl < dr): fl.add(x - 1); moves[x] = -1
        # recession at a gap: anyon x with an error-free side towards a neighbour, moving away from it
        for i, x in enumerate(A):
            m = moves.get(x, 0)
            if i + 1 < len(A) and not any(e in E for e in range(x, A[i+1])) and m == -1: rec += 1
            if i > 0 and not any(e in E for e in range(A[i-1], x)) and m == 1: rec += 1
        E ^= fl; t += 1
if __name__=="__main__":
 for n in [5,6,7]:
    for c in [0.2, 0.5, 1.0]:
        Ts = []; recs = []
        for l in range(1, 6 if n < 7 else 5):
            T, r = inf_run(pattern(n, l, c)); Ts.append(T); recs.append(r)
        g = Ts[-1] / Ts[-2]
        print(f'n={n} c={c}: T={Ts} growth {g:.2f} exponent log(g)/log(n-1)={math.log(g)/math.log(n-1):.3f} gap-recessions={recs}')
