"""Float survey of the d = 4 certificate design of Cert4.lean (c = 15, beta = 3):
region I exact neighbour sums (t <= T0), region II intervals with exact sums for s <= S1
and cells in y = r/s with per-cell mu. Prints (region I margin, (region II margin, i, x0)).
Arguments are set in the last loop: (T0, S1, NI, NY). Cert4 uses (30, 20, 100, 25)."""
import sys
from math import floor
c=15; B=6
def star(rho,A,th): return rho-((c+1)*(1-rho)*(1+th)/(c*A-1)+(2-rho)*th)
def ell(s,r,mu):
    return 1/((s-r)*(c-1)/(2*(r+1)) + 2*r*c*mu/((c-1)*(s-r+1)))
def th_nb(s,mu):
    L=[ell(s,r,mu) for r in range(s)]+[0,0]
    return max((L[k-1] if k>=1 else 0)+L[k+1] for k in range(s+1))
def run(T0,S1,NI,NY):
    w1=9
    for t in range(1,T0+1):
        n=4*t+1
        for s in range(1,2*t):
            fac=1-(c+1)*2*t/(2*c*n-(2*c+B)*s+B)
            A=(6*t+1-s)/(2*t-s); mu=(6*t+1-s)/(2*t-s+1)
            w1=min(w1,star(fac*fac,A,th_nb(s,mu)))
    w2=(9,)
    S=S1+1
    for i in range(NI):
        x0=2*i/NI; x1=2*(i+1)/NI
        fI=1-(c+1)*2/(8*c-(2*c+B)*x1)
        A=(6-x0)/(2-x0); muI=1+4/(2-x0+1/T0)
        lo=max(1,floor(x0*T0)+1)
        th=max([th_nb(s,muI) for s in range(lo,S1+1)]+[0])
        lam=0
        for k in range(NY):
            ya=k/NY; yb=(k+1)/NY
            den=2-x0*(1+ya)+1/T0
            muc=max(muI,(6-x1*(1-ya))/den) if den>0 else 1e9
            R=(c-1)/2*(1-yb)/(yb+1/S)+2*c*muc/(c-1)*ya/(1-ya+1/S)
            lam=max(lam,1/R)
        th=max(th,2*lam)
        m=star(fI*fI,A,th)
        if m<w2[0]: w2=(m,i,x0)
    return w1,w2
for a in [(30,20,100,25),(40,30,200,50)]:
    print(a,run(*a),flush=True)
