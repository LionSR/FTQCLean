"""Certified checks for the parity form E_par of Lemma 5 (qhb_crude_route.md, Section 11).

1. max E_par / E_old over 2 <= t < 40 at n0 (E_old from crude_small_t_arb.py).
2. E_par < 1 at n0 for 4 <= t <= 59 and 4 <= s <= 2t (arb balls, certified).
3. Sanity: the exact ratio V B / L^2 <= E_par for t < 15, n0 <= n < n0 + 6.
"""
from flint import arb, fmpq, ctx
from math import comb
ctx.prec=200
import sys; import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from crude_small_t_arb import E as Eold, q
def Epar(t,n,s):
    tt,nn=q(t),q(n)
    N=n-s; R=q(3*(N-t+1)); rho=R/tt; rho0=3*(nn-tt+1)/tt
    w=lambda NN,k: q(3**k*comb(NN,k))
    def F(k):
        f=q(1)
        for i in range(k): f*= (tt-i)/R
        return f
    if s%2==0:
        m=s//2; qq=(tt-m)/R; P=sum(q(comb(s+1,2*j))*qq**j for j in range(s//2+2))
        Bb=q(2)**s*w(N,t)*rho/(rho-1)*F(m)*P
    else:
        m=(s-1)//2; qq=(tt-m-1)/R; P=sum(q(comb(s+1,2*j+1))*qq**j for j in range(s//2+2))
        Bb=q(2)**s*w(N,t)*rho/(rho-1)*F(m+1)*P
    Lam=q(1)
    for sg in range(1,s): Lam*= 1-4*tt/(3*nn-5*sg+2)
    return w(n,t)*rho0/(rho0-1)*Bb/(w(n-1,t)*Lam)**2
worst_ratio=max((Epar(t,6*t-1,s)/Eold(t,s)).upper() for t in range(2,40) for s in range(1,2*t+1))
print("max E_par/E_old:", worst_ratio.str(6,radius=False))
ok=all(Epar(t,6*t-1,s)<1 for t in range(4,60) for s in range(4,2*t+1))
print("certified E_par < 1 at n0 for 4<=t<=59, 4<=s<=2t:", ok)
print("max E_par there:", max(Epar(t,6*t-1,s).upper() for t in range(4,60) for s in range(4,2*t+1)).str(6,radius=False))
# exactness sanity vs true ratio
from fractions import Fraction
bad=0
for t in range(2,15):
  for n in range(6*t-1,6*t+6):
    V=sum(3**i*comb(n,i) for i in range(t+1))
    for s in range(1,2*t+1):
      L=sum((-1)**m*comb(s-1,m)*3**(t-m)*comb(n-s,t-m) for m in range(t+1))
      B=sum(comb(n-s,j)*comb(s,r)*2**s*3**j for j in range(t+1) for r in range(s+1) if s+r+2*j<=2*t)
      if not (q(V*B)/q(L*L) <= Epar(t,n,s)): bad+=1
print("violations of R <= E_par:", bad)
