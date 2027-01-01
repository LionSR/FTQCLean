from math import comb
from fractions import Fraction
import sympy as sp
from sympy.solvers.simplex import lpmax
def K(k,x,n,q=4): return sum((-1)**j*(q-1)**(k-j)*comb(x,j)*comb(n-x,k-j) for j in range(k+1))
def lp_exact(n,d):
    idx=list(range(d,n+1))
    if not idx: return sp.Integer(1)
    A=sp.symbols('A%d:%d'%(d,n+1))
    cons=[a>=0 for a in A]
    for k in range(1,n+1):
        cons.append(K(k,0,n)+sum(K(k,i,n)*a for i,a in zip(idx,A))>=0)
    v,_=lpmax(1+sum(A),cons)
    return v
cases=[(3,2,18),(3,3,15),(3,4,12),(3,5,9),(5,1,19),(5,2,14),(5,3,9),(7,1,17),(7,2,10),(11,1,13),(3,1,21)]
for D in (10,9):
  for p,c,f in cases:
    v=lp_exact(f,D); need=2**(f-c)
    print(D,(p,c,f),'LPmax',v,float(v),'need',need,'EXCLUDED' if v<need else 'allowed')
