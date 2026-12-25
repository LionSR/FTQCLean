import sys
# LakeRing.step at v = inf, exhaustive on rings of size N, exact cycle detection on error sets.
def anyons(E, N): return [x for x in range(N) if (((x-1) % N) in E) != (x in E)]
def step(E, N):
    A = anyons(E, N); fl = set()
    if len(A) < 2: return E
    for x in A:
        others = [y for y in A if y != x]
        dcw = min((y - x) % N for y in others); dccw = min((x - y) % N for y in others)
        if dcw < dccw: fl.add(x)
        elif dccw < dcw: fl.add((x - 1) % N)
    return E ^ fl
for N in map(int, sys.argv[1:]):
    stuck = 0; maxT = 0; ex = None
    for mask in range(2**N):
        E = frozenset(i for i in range(N) if mask >> i & 1); seen = set(); t = 0
        while anyons(E, N):
            if E in seen: stuck += 1; ex = ex or sorted(anyons(E, N)); break
            seen.add(E); E = frozenset(step(set(E), N)); t += 1
        maxT = max(maxT, t)
    print('N', N, 'never decoded:', stuck, 'example anyons', ex, 'max T', maxT)
