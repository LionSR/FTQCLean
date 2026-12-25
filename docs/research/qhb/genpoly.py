# Exact polynomials in m (n = m + n0) for V_t(n), B_t(n, s), L_t(s), as Lean expressions.
from fractions import Fraction as Fr
from math import comb
import json, sys
def K(n,k,s): return sum((-1)**j*3**(k-j)*comb(s,j)*comb(n-s,k-j) for j in range(k+1))
def L(n,s,t): return sum(K(n,k,s) for k in range(t+1))
def V(n,t): return sum(3**i*comb(n,i) for i in range(t+1))
def Bv(n,s,t): return sum(comb(n-s,j)*comb(s,r)*2**s*3**j for j in range(t+1) for r in range(s+1) if s+r+2*j<=2*t)
def interp(f,deg):
    xs=list(range(deg+1)); y=[Fr(f(x)) for x in xs]; n=deg+1
    A=[[Fr(x)**k for k in range(n)] for x in xs]
    for i in range(n):
        for j in range(i+1,n):
            fc=A[j][i]/A[i][i]; A[j]=[a-fc*c for a,c in zip(A[j],A[i])]; y[j]-=fc*y[i]
    c=[0]*n
    for i in reversed(range(n)): c[i]=(y[i]-sum(A[i][k]*c[k] for k in range(i+1,n)))/A[i][i]
    return c
def lean(c):
    terms=[]
    for k,v in enumerate(c):
        if v==0: continue
        vs = f"({v.numerator}/{v.denominator})" if v.denominator!=1 else (f"({v.numerator})")
        terms.append(vs if k==0 else (f"{vs} * m" if k==1 else f"{vs} * m ^ {k}"))
    return ' + '.join(terms) if terms else '0'
out={}
for t in (1,3):
    n0=6*t-1
    d={'V':lean(interp(lambda m:V(m+n0,t),t))}
    for s in range(1,2*t+1):
        d[f'L{s}']=lean(interp(lambda m:L(m+n0,s,t),t))
        d[f'B{s}']=lean(interp(lambda m:Bv(m+n0,s,t),t))
        d[f'D{s}']=lean(interp(lambda m:L(m+n0,s,t)**2-V(m+n0,t)*Bv(m+n0,s,t),2*t))
    out[t]=d
json.dump(out,open('polys.json','w'),indent=1)
print(json.dumps(out,indent=1)[:1500])
