import numpy as np
from scipy.optimize import linprog
from math import comb
def kraw(n,j,i): return sum((-1)**m*3**(j-m)*comb(i,m)*comb(n-i,j-m) for m in range(j+1))
def feas(t, Ssupp, Bsupp=None):
    n,d=6*t-1,2*t+1; P=2.0**(n-1); N=n+1
    Bsupp=Bsupp or list(range(2*t+1))
    nv=len(Bsupp)+len(Ssupp)
    def wrow(i):
        r=np.zeros(nv)
        for a,j in enumerate(Bsupp): r[a]=kraw(n,j,i)-(P if i==j else 0)
        for a,j in enumerate(Ssupp): r[len(Bsupp)+a]=-((-1)**i)*kraw(n,j,i)
        return r
    Z=[i for i in range(1,N) if (i%2==1 or i<=2*t)]
    Aeq=[wrow(0)];beq=[0]; Aub=[];bub=[]
    for i in range(1,N):
        Aub.append(-wrow(i)); bub.append(-1.0 if i in Z else 0.0)
    bounds=[(None,None)]*len(Bsupp)+[(0,None)]*len(Ssupp)
    r=linprog(np.zeros(nv),A_ub=Aub,b_ub=bub,A_eq=Aeq,b_eq=beq,bounds=bounds,method='highs')
    return r.status==0
for t in (2,3,4,5):
    tests={'{2t}':[2*t],'{2t-2,2t}':[2*t-2,2*t],'{4..2t even}':list(range(4,2*t+1,2)),'{2,..,2t even}':list(range(2,2*t+1,2)),'{0..2t even}':list(range(0,2*t+1,2))}
    print(t,{k:feas(t,v) for k,v in tests.items()})
