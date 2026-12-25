import numpy as np, sympy as sp
from scipy.optimize import linprog
from math import comb
def kraw(n,j,i): return sum((-1)**m*3**(j-m)*comb(i,m)*comb(n-i,j-m) for m in range(j+1))
def run(t):
    n,d=6*t-1,2*t+1; P=2**(n-1); N=n+1
    Bs=list(range(2*t+1)); Ss=list(range(2,2*t+1,2))
    nv=len(Bs)+len(Ss)+1
    def wrow(i,exact=False):
        r=[0]*nv
        for a,j in enumerate(Bs): r[a]=kraw(n,j,i)-(P if i==j else 0)
        for a,j in enumerate(Ss): r[len(Bs)+a]=-((-1)**i)*kraw(n,j,i)
        return r
    Z=[i for i in range(1,N) if (i%2==1 or i<=2*t)]
    Aeq=[np.array(wrow(0),float)];beq=[0.0]
    Aub=[];bub=[];rowsZ=[]
    for i in range(1,N):
        r=-np.array(wrow(i),float)
        if i in Z: r[-1]=1.0
        Aub.append(r);bub.append(0.0)
    # scale: wB_0 = 1
    e=np.zeros(nv);e[0]=1;Aeq.append(e);beq.append(1.0)
    bounds=[(None,None)]*len(Bs)+[(0,None)]*len(Ss)+[(0,None)]
    c=np.zeros(nv);c[-1]=-1
    res=linprog(c,A_ub=Aub,b_ub=bub,A_eq=Aeq,b_eq=beq,bounds=bounds,method='highs')
    x=res.x
    # identify active set and solve exactly
    act=[]
    W=lambda i: sum(a*b for a,b in zip(wrow(i),x))
    xs=sp.symbols('x0:%d'%nv)
    eqs=[sum(c_*v for c_,v in zip(wrow(0),xs)), xs[0]-1]
    for i in range(1,N):
        val=W(i)-(x[-1] if i in Z else 0)
        if abs(val)<1e-9*max(1,abs(W(i))):
            eqs.append(sum(c_*v for c_,v in zip(wrow(i),xs)) - (xs[-1] if i in Z else 0))
    for a in range(len(Ss)):
        if x[len(Bs)+a]<1e-12: eqs.append(xs[len(Bs)+a])
    sol=sp.solve(eqs,xs,dict=True)
    return sol, Bs, Ss
for t in (2,3,4):
    sol,Bs,Ss=run(t)
    if len(sol)!=1: print(t,'not unique', len(sol)); continue
    s=sol[0]; xs=sorted(s.keys(),key=lambda v:int(str(v)[1:]))
    vals=[s[v] for v in xs]
    print(t,'wB',vals[:len(Bs)],'\n   wS(even 2..2t)',vals[len(Bs):len(Bs)+len(Ss)],' mu',vals[-1])
