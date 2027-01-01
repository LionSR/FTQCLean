# Along X-events (frontier anyon moving outward with both readings old relative to tau), print the
# pre-tau excesses c = m - (u - tau) v of both readings (lake_nl.md, section 4), for a given set.
import sys
sys.path.insert(0, '/tmp/claude-0/s/467985494031/scratchpad/nl')
def run(Estr, v, tau, T=200):
    N = len(Estr); E = [int(c) for c in Estr]; S = N + 1
    anyon = lambda E: [(E[x] if x < N else 0) ^ (E[x-1] if x > 0 else 0) for x in range(S)]
    A = anyon(E); mp = [0]*S; mm = [0]*S; out = []
    for t in range(T):
        xs = [x for x in range(S) if A[x]]
        if not xs: break
        for _ in range(v):
            mp = [1 if r > 0 and A[r-1] else (mp[r-1]+1 if r > 0 and mp[r-1] else 0) for r in range(S)]
            mm = [1 if r < S-1 and A[r+1] else (mm[r+1]+1 if r < S-1 and mm[r+1] else 0) for r in range(S)]
        d = {}
        for x in xs:
            if mm[x] and (mp[x] == 0 or mm[x] < mp[x]): d[x] = 1
            elif mp[x] and (mm[x] == 0 or mp[x] < mm[x]): d[x] = -1
            else: d[x] = 0
        if t >= tau and len(xs) >= 2:
            th = (t - tau + 1)*v
            for x, side in ((xs[0], -1), (xs[-1], 1)):
                if d[x] == side and all(m == 0 or m > th for m in (mp[x], mm[x])):
                    c_out = (mp[x] if side == -1 else mm[x]) - (t - tau)*v
                    c_in = (mm[x] if side == -1 else mp[x]) - (t - tau)*v
                    out.append((t, 'L' if side == -1 else 'R', x, c_out, c_in, xs))
        fl = set()
        for x in xs:
            if d[x] == 1: fl.add(x)
            if d[x] == -1: fl.add(x - 1)
        for r in fl: E[r] ^= 1
        A = anyon(E)
    return out
if __name__ == '__main__':
    for ev in run(sys.argv[1], int(sys.argv[2]), int(sys.argv[3])): print('X-event t=%d %s x=%d c_out=%d c_in=%d anyons=%s' % ev)
