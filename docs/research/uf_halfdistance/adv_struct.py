# Adversarial growth on structured graphs: rings (S = 0, d = L), lines with two open ends
# (d = k + 1), and small toric/planar codes. All errors of weight s with 2s < d (t = 0).
import sys, itertools, adversary as A
import uf

def ring(L): return A.Inst(L, [(i, (i + 1) % L) for i in range(L)], [], [])
def line(k):  # open vertices 0 and k+1
    return A.Inst(k + 2, [(i, i + 1) for i in range(k + 1)], [0, k + 1], [])
def from_uf(g, lg):
    ends = list(g.edges); n = g.nv
    I = A.Inst.__new__(A.Inst); I.n, I.ends, I.O, I.m = n, ends, set(g.boundary), len(ends)
    # S = relative cycles with trivial logical parity
    Z = A.all_in(A.relcycles(n, ends, I.O)) if len(ends) <= 22 else None
    return I, lg

fam = sys.argv[1]; size = int(sys.argv[2]); MODE = sys.argv[3] if len(sys.argv) > 3 else 'adv'
if fam in ('ring', 'line'):
    I = ring(size) if fam == 'ring' else line(size)
    d = I.d; n = 0
    for s in range(1, (d - 1) // 2 + 1):
        for P in itertools.combinations(range(I.m), s):
            z = sum(1 << e for e in P); n += 1
            if I.failing(z, (), MODE) is not None:
                print('FAIL', fam, size, 'z', bin(z)); sys.exit()
    print(fam, size, 'd', d, 'cases', n, 'no failure (adversarial growth)')
