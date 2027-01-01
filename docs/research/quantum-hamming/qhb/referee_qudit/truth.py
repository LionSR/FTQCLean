from fractions import Fraction as Fr
from math import comb
def polymul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]+=x*y
    return r
def polypow(p,e,cap):
    r=[1]
    for _ in range(e): r=polymul(r,p)[:cap+1]
    return r
def Pk(c,a,b,k):  # [z^k](1+cz)^a(1-z)^b
    return sum(c**(k-j)*comb(a,k-j)*(-1)**j*comb(b,j) for j in range(0,k+1)) if k>=0 else 0
def L(c,n,t,s): return Pk(c,n-s,s-1,t)
def V(c,n,t): return sum(c**i*comb(n,i) for i in range(t+1))
def B(c,n,t,s): return sum(comb(n-s,j)*comb(s,r)*(c-1)**r*2**(s-r)*c**j for r in range(s+1) for j in range(n-s+1) if s+r+2*j<=2*t)
beta=Fr(5,2)
def ubar(c,n,t,s): return Fr(t, c*n-(c+beta)*s+beta)
bad=[]; worstS=(9,None); worstE=0
for c in (24,35,48,63,80):
  for t in range(1,21 if c<63 else 16):
    for n in sorted({4*t+1,4*t+2,5*t,8*t}):
      Vv=V(c,n,t)
      for s in range(1,2*t+1):
        Ls=L(c,n,t,s); a,b=n-1-s,s-1; P=Pk(c,a,b,t-1)
        if not (Ls>0 and Fr(P,Ls)<=ubar(c,n,t,s)): bad.append(('L3',c,t,n,s))
        E=Fr(Vv*B(c,n,t,s),Ls*Ls); worstE=max(worstE,float(E))
        if s<=2*t-1:
          rho=(1-(c+1)*ubar(c,n,t,s))**2
          m=n-s-1; M=2*t-s
          G=polymul(polypow([1,0,c],m,M),polypow([2,c-1],s,M))[:M+1]
          G+= [0]*(M+1-len(G))
          N=lambda x: G[x] if 0<=x<=M else 0
          F2=sum(G[:max(M-1,0)])            # F(M-2) = sum_{x<=M-2}
          lhs=rho*N(M); rhs=(c+1)*(1-rho)*F2+(2-rho)*N(M-1)
          # also check B identities
          assert B(c,n,t,s)==sum(G[:M+1])+c*F2 and B(c,n,t,s+1)==2*sum(G[:M])+(c-1)*F2
          marg=float((lhs-rhs)/N(M)) if N(M) else None
          if lhs<rhs: bad.append(('S',c,t,n,s))
          if marg is not None and marg<worstS[0]: worstS=(marg,(c,t,n,s))
print("violations:",bad[:10],len(bad)); print("max E (crude ratio):",worstE); print("min (S) margin rho - rhs/N(M):",worstS)
