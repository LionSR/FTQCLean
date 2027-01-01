from math import comb
import sympy as sp
from sympy.solvers.simplex import lpmax
def K(k,x,n,q=4): return sum((-1)**j*(q-1)**(k-j)*comb(x,j)*comb(n-x,k-j) for j in range(k+1))
memo={}
def lp_exact(n,d):
    if (n,d) in memo: return memo[(n,d)]
    idx=list(range(d,n+1))
    if not idx: memo[(n,d)]=sp.Integer(1); return memo[(n,d)]
    A=sp.symbols('A%d:%d'%(d,n+1))
    cons=[a>=0 for a in A]+[K(k,0,n)+sum(K(k,i,n)*a for i,a in zip(idx,A))>=0 for k in range(1,n+1)]
    v,_=lpmax(1+sum(A),cons); memo[(n,d)]=v; return v
for D in (10,9):
    surv=[]
    for p in (3,5,7,11,23):
        for c in range(0,24//p+1):
            f=24-p*c
            f2s=range(0,f+1,2) if p==3 else [0]
            for f2 in f2s:
                f1=f-f2
                if c==0 and f2==0: continue
                reasons=[]
                k1=f1-c
                if k1>0 and lp_exact(f1,D)<2**k1: reasons.append('fixed')
                k2=f2-2*c
                if k2>0 and lp_exact(f2,D)<2**k2: reasons.append('omega')
                L=c*p+f2; kE=c*(p-1)+f2
                if lp_exact(L,D)<2**kE: reasons.append('E')
                if not reasons: surv.append((p,c,f1,f2))
    print('D',D,'surviving (p,c,f1,f2):',surv,flush=True)
