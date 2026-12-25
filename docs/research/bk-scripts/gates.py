import sys, random, math

from senum import Code
def H(P,j):
    x,z,p=P; xb=x>>j&1; zb=z>>j&1
    x=(x&~(1<<j))|(zb<<j); z=(z&~(1<<j))|(xb<<j); return (x,z,(p+2*xb*zb)%4)
def Sg(P,j):
    x,z,p=P; xb=x>>j&1; return (x, z^(xb<<j), (p+xb)%4)
def CX(P,c,t):
    x,z,p=P; x^=(x>>c&1)<<t; z^=(z>>t&1)<<c; return (x,z,p)
def randgate(n):
    g=random.randrange(3)
    if g==2: c,t=random.sample(range(n),2); return lambda P:CX(P,c,t)
    j=random.randrange(n); return (lambda P:H(P,j)) if g==0 else (lambda P:Sg(P,j))
def score(ps,n,r0):
    C=Code(ps[:n-1],ps[n-1],ps[n],n); a,b=C.best(r0)
    return max(a-r0,b-1),a,b
