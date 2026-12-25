import sys, numpy as np
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lake_conjecture2'))
from sim1d import step_messages, feedback
L = int(sys.argv[1]); v = int(sys.argv[2])
kinds = {}; examples = {}
for mask in range(2**L):
    err = np.array([(mask >> i) & 1 for i in range(L)])
    an = (err + np.roll(err, 1)) % 2
    mp = np.zeros(L, int); mm = np.zeros(L, int); seen = {}; t = 0; states = []
    while an.any():
        key = (an.tobytes(), mp.tobytes(), mm.tobytes())
        if key in seen:
            per = t - seen[key]
            cycA = [tuple(np.nonzero(s)[0]) for s in states[seen[key]:]]
            nA = len(cycA[0])
            dists = sorted(set((b - a) % L for A in cycA for a, b in zip(A, A[1:] + A[:1])))
            k = ('period', per, 'anyons', nA, 'gaps', tuple(dists))
            kinds[k] = kinds.get(k, 0) + 1
            examples.setdefault(k, (mask, cycA[:4]))
            break
        seen[key] = t; states.append(an.copy())
        for _ in range(v): mp, mm = step_messages(an, mp, mm, L)
        an, _ = feedback(an, mp, mm); t += 1
for k, c in sorted(kinds.items(), key=lambda x: -x[1])[:12]:
    print(c, k, examples[k])
