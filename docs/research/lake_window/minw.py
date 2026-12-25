# Greedy minimisation of the error weight of a set subject to a predicate on (chain3, lateX, Xratio),
# evaluated exactly by nlc6 (cubic-barrier's nl.c + single-set mode).
import subprocess, random, sys, os
def ev(s, v):
    out = subprocess.run(['./nl_eval', str(v), '0'], env=dict(os.environ, SET=s), capture_output=True, text=True).stdout.split()
    return int(out[0]), int(out[1]), float(out[2])
def minimise(s, v, pred, rounds=3, seed=0):
    rng = random.Random(seed); s = list(s)
    improved = True
    while improved:
        improved = False
        ones = [i for i, c in enumerate(s) if c == '1']; rng.shuffle(ones)
        for i in ones:
            t = s.copy(); t[i] = '0'
            if pred(*ev(''.join(t), v)): s = t; improved = True
        # shifts
        ones = [i for i, c in enumerate(s) if c == '1']; rng.shuffle(ones)
        for i in ones[:40]:
            for d in (-1, 1):
                j = i + d
                if 0 <= j < len(s) and s[j] == '0':
                    t = s.copy(); t[i] = '0'; t[j] = '1'
                    # accept a shift only if it enables a removal afterwards
                    for k in [k for k, c in enumerate(t) if c == '1']:
                        u = t.copy(); u[k] = '0'
                        if pred(*ev(''.join(u), v)): s = u; improved = True; break
                    if improved: break
            if improved: break
    st = ''.join(s).strip('0')
    return st, st.count('1')
if __name__ == '__main__':
    v = int(sys.argv[1]); mode = sys.argv[2]; s = sys.argv[3]
    pred = {'chain3': lambda c3, lx, xr: c3 >= 1, 'late': lambda c3, lx, xr: lx >= 1,
            'k15': lambda c3, lx, xr: xr >= 1.5, 'k2': lambda c3, lx, xr: xr >= 2.0}[mode]
    assert pred(*ev(s, v)), 'start set does not satisfy the predicate'
    best = None
    for seed in range(int(sys.argv[4]) if len(sys.argv) > 4 else 4):
        st, w = minimise(s, v, pred, seed=seed)
        if best is None or w < best[1]: best = (st, w)
    print(f'v={v} {mode}: start weight {s.count("1")} -> minimal found {best[1]} (length {len(best[0])}) set {best[0]}  eval {ev(best[0], v)}')
