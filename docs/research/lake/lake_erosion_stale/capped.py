"""Does the stale-message lock survive Lake's message cap m_max?  1D, original feedback
(Def. 4.3's extra motion is normal to x and is empty in 1D).  Two overflow rules:
'sat' (m+1 > m_max -> m_max) and 'reset' (m+1 > m_max -> 0).  Adversarial search over
initial fields with values in {0..m_max} maximising the clearing time of small islands."""
import random, sys

def anyons(E):
    return [x for x in range(min(E) if E else 0, (max(E) + 2) if E else 0)
            if ((x - 1) in E) != (x in E)]

def run(E, mp0, mm0, v, mmax, rule, T, lo, hi):
    n = hi - lo
    mp = mp0[:]; mm = mm0[:]; E = set(E)
    def inc(m):
        if m == 0: return 0
        if m + 1 <= mmax: return m + 1
        return mmax if rule == 'sat' else 0
    for t in range(T):
        A = set(anyons(E))
        if not A: return t
        for _ in range(v):
            mp = [0] + [1 if (lo + i - 1) in A else inc(mp[i - 1]) for i in range(1, n)]
            mm = [1 if (lo + i + 1) in A else inc(mm[i + 1]) for i in range(n - 1)] + [0]
        fl = set()
        for x in A:
            a, b = mp[x - lo], mm[x - lo]
            if b != 0 and (a == 0 or b < a): fl.add(x)
            elif a != 0 and (b == 0 or a < b): fl.add(x - 1)
        E ^= fl
        if any(x < lo + 2 or x > hi - 3 for x in E): return T  # escaped window
    return None

def search(v, mmax, rule, W, iters, seed):
    rng = random.Random(seed)
    T = 200; lo, hi = -(T + 2) * v - 5, (T + 2) * v + W + 5
    n = hi - lo
    best = (-1, None)
    for it in range(iters):
        E = sorted(rng.sample(range(W), rng.choice([1, 2, W - 1 if W > 2 else 1])))
        mp0 = [rng.randint(0, mmax) for _ in range(n)]
        mm0 = [rng.randint(0, mmax) for _ in range(n)]
        tc = run(E, mp0, mm0, v, mmax, rule, T, lo, hi)
        tc = T if tc is None else tc
        # hill climb a little
        for _ in range(30):
            i = rng.randrange(n); which = rng.random() < .5
            arr = mp0 if which else mm0
            old = arr[i]; arr[i] = rng.randint(0, mmax)
            t2 = run(E, mp0, mm0, v, mmax, rule, T, lo, hi); t2 = T if t2 is None else t2
            if t2 >= tc: tc = t2
            else: arr[i] = old
        if tc > best[0]: best = (tc, E)
    return best

def lock(v, mmax, rule, N):
    """The Lean counterexample's fields, clipped to the cap."""
    T = 4 * N + 40; lo, hi = -(T + 2) * v - 5, (T + 2) * v + v + 6
    mp0 = [0] * (hi - lo); mm0 = [0] * (hi - lo)
    for r in range(lo, hi):
        if r == 1: mp0[r - lo] = 1
        else: mp0[r - lo] = min(mmax, max(0, 2 * N + 1 + r // v))
        mm0[r - lo] = min(mmax, max(0, 2 * N + 2 - r // v))
    return run(range(v + 1), mp0, mm0, v, mmax, rule, T, lo, hi)

if __name__ == '__main__':
    for v in [3, 6]:
        for rule in ['sat', 'reset']:
            for mmax in [4, 8, 16, 32]:
                lk = max(lock(v, mmax, rule, N) or 999 for N in [2, 5, 10, 20, 40])
                print(f"v={v} rule={rule} mmax={mmax}: clipped lock clears by {lk}", flush=True)
