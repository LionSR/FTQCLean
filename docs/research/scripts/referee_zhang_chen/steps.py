"""Referee's exact checks of the intermediate claims of Zhang-Chen SM S4-S8 at n0 = 6t-1."""
from math import comb, isqrt
from fractions import Fraction as Fr
import sys
from ratio import P, L, V, c as cfull
def w(j, N): return 3**j * comb(N, j) if 0 <= j <= N else 0
def Vv(j, N): return sum(w(l, N) for l in range(0, j+1)) if j >= 0 else 0
def I(t, n, s):  # |S_t ∩ (S_t+z)| in length n (exact-weight-t shells), wt z = s
    tot = 0
    for e in range(0, min(t, n-s)+1):
        for b in range(s+1):
            for cc in range(s-b+1):
                a = s-b-cc
                if e+b+cc == t and e+a+cc == t:
                    tot += comb(n-s, e)*3**e*comb(s, b)*comb(s-b, cc)*2**cc
    return tot
bad = []
def chk(cond, *info):
    if not cond: bad.append(info); print('FAIL', *info)
def main():
    T = int(sys.argv[1]) if len(sys.argv) > 1 else 30
    for t in range(1, T+1):
        n0 = 6*t-1
        Cs = {s: cfull(t, n0, s) for s in range(0, 2*t+2)}
        Ls = {s: L(t, s, n0) for s in range(0, 2*t+2)}
        R = {s: Fr(V(t, n0)*Cs[s], Ls[s]**2) for s in range(1, 2*t+1)}
        # starting values (S81), (S82)
        chk(R[1] <= Fr(12*t*(6*t-1), (14*t-3)**2) and R[1] < Fr(1, 2), 'S81', t)
        if t >= 2: chk(R[2] <= Fr(9*t*(3*t-1)**2*(11*t-3), (7*t-3)**4) < 1, 'S82', t)
        for s in range(1, 2*t):
            Is = I(t, n0-1, s); Ms = L(t-1, s, n0-1)
            chk(Cs[s+1] == Cs[s]-Is, 'S31', t, s)
            chk(Ls[s+1] == Ls[s]-4*Ms, 'S32', t, s)
            if s >= 2:
                u = Fr(Ms, Ls[s])
                chk(0 < u <= Fr(t, 18*t-5*s-1), 'S36', t, s)
                Tts = Fr((18*t-5*s-1)**2, 8*t*(16*t-5*s-1))
                chk(Fr(Cs[s], Is) <= Tts, 'S37', t, s, float(Fr(Cs[s], Is)), float(Tts))
                chk(R[s+1] <= R[s], 'monotone in s', t, s)
                # node-edge decomposition S38-S46
                r = 2*t-s; N = 6*t-2-s
                Cn = [cc for cc in range(0, min(s, r)+1) if (cc-s) % 2 == 0]
                En = [e for e in range(0, min(s, r-1)+1) if (e-s) % 2 != 0]
                D = {}; alpha = {}
                for cc in Cn:
                    m = s-cc; l = (r-cc)//2
                    D[cc] = comb(s, cc)*2**cc*comb(m, m//2)*w(l, N)
                    alpha[cc] = sum((1 if j == 0 else 2)*Fr(comb(m, m//2-j), comb(m, m//2))*Fr(Vv(l-j, N+1), w(l, N)) for j in range(0, min(m//2, l)+1))
                B = {}; beta = {}
                for e in En:
                    rho = (r-e-1)//2; m = s-e
                    B[e] = comb(s, e)*2**e*comb(m, (m-1)//2)*w(rho, N)
                    beta[e] = 2*sum(Fr(comb(m, (m-1)//2-j), comb(m, (m-1)//2))*Fr(Vv(rho-j, N+1), w(rho, N)) for j in range(0, min((m-1)//2, rho)+1))
                chk(sum(D.values()) == Is, 'S44 I', t, s)
                chk(sum(alpha[cc]*D[cc] for cc in Cn)+sum(beta[e]*B[e] for e in En) == Cs[s], 'S44 C', t, s)
                A_ = Fr(3*(r+4*t-1)*(2*r+12*t-3), (r+12*t-3)**2)
                B_ = Fr(9*(r+8*t)*(r+4*t-1), (r+12*t+1)**2)
                G_ = Fr(2*r, 3*(r+8*t-2))
                for cc in Cn: chk(alpha[cc] <= A_, 'alpha<=A', t, s, cc)
                for e in En:
                    if e >= 1:
                        rho = (r-e-1)//2
                        gam = Fr((e+1)*(rho+1), 3*e*(N-rho))
                        chk(Fr(B[e]**2, D[e-1]*D[e+1]) == gam, 'S45', t, s, e)
                        chk(gam <= G_, 'gamma<=G', t, s, e)
                        chk(beta[e] <= B_, 'beta<=B', t, s, e)
                    else:
                        chk(Fr(B[0]) == Fr(D[1], s+1), 'S46', t, s)
                        q0 = Fr(r-1, 3*(8*t+r-1)); H = 2*(1+3*q0)/(1-q0)**2
                        chk(beta[0] <= H, 'beta0<=H', t, s)
        print('t', t, 'done; failures so far', len(bad), flush=True)
    print('TOTAL FAILURES', len(bad))

if __name__ == '__main__':
    main()
