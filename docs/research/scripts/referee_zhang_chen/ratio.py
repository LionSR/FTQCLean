"""Referee's exact check of Zhang-Chen (arXiv:2606.15558) eq. (3) and the key inequality (4):
R_{n,t}(s) = V_t(n) c_t(n,s) / L_t^{(n)}(s)^2 <= 1 for 1 <= s <= 2t, and L_t^{(n)}(i) != 0 for 0<=i<=2t.
All in exact integer / Fraction arithmetic."""
from math import comb
from fractions import Fraction
import sys
def P(i, s, n):          # quaternary Krawtchouk
    return sum((-1)**j * 3**(i-j) * comb(s, j) * comb(n-s, i-j) for j in range(i+1))
def L(t, s, n): return sum(P(i, s, n) for i in range(t+1))
def V(t, n): return sum(3**j * comb(n, j) for j in range(t+1))
def c(t, n, s):          # |B_t ∩ (B_t + z)|, wt z = s, direct count
    tot = 0
    for e in range(0, min(t, n-s)+1):        # weight outside the support
        out = comb(n-s, e) * 3**e
        for b in range(s+1):                  # coords equal to z_i
            for cc in range(s-b+1):           # 'other' symbols (2 choices each)
                a = s - b - cc                # zeros
                if e + b + cc <= t and e + a + cc <= t:
                    tot += out * comb(s, b) * comb(s-b, cc) * 2**cc
    return tot
def check_identity(n, t):
    for s in range(n+1):
        lhs = sum(L(t, i, n)**2 * P(i, s, n) for i in range(n+1))
        assert lhs == 4**n * c(t, n, s), (n, t, s)
if __name__ == '__main__':
    for n in range(1, 13):
        for t in range(0, n+1): check_identity(n, t)
    print('identity (3) holds for all n <= 12, all t, all s')
    T = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    worst = []
    for t in range(1, T+1):
        mx = (Fraction(0), None)
        for n in range(6*t-1, NMAX+1):
            for i in range(0, 2*t+1):
                assert L(t, i, n) != 0, ('zero Lloyd value', t, n, i)
            for s in range(1, 2*t+1):
                R = Fraction(V(t, n) * c(t, n, s), L(t, s, n)**2)
                if R > mx[0]: mx = (R, (n, s))
                if R > 1: print('VIOLATION', t, n, s, float(R))
        worst.append((t, float(mx[0]), mx[1]))
        print('t', t, 'max R over 6t-1<=n<=%d:' % NMAX, float(mx[0]), 'at (n,s)', mx[1], flush=True)
