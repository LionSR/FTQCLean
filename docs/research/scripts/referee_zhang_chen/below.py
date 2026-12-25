"""Below the Rains length: where does R_{n,t}(s) <= 1 (or L != 0) fail for n < 6t-1?"""
from fractions import Fraction as Fr
from ratio import V, L, c
for t in range(1, 9):
    out = []
    for n in range(2*t+1, 6*t-1):
        zero = [i for i in range(0, 2*t+1) if L(t, i, n) == 0]
        mx = max((Fr(V(t, n)*c(t, n, s), L(t, s, n)**2) for s in range(1, 2*t+1) if L(t, s, n) != 0), default=None)
        out.append((n, 'L=0 at %s' % zero if zero else '', round(float(mx), 3)))
    bad = [o for o in out if o[1] or o[2] > 1]
    print('t', t, 'first n>=2t+1 with R<=1 and no zero:', next((o[0] for o in out if not o[1] and o[2] <= 1), None),
          '| failing n:', [o[0] for o in bad][:12])
