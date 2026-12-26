import os  # read sibling scripts from this folder
if "__file__" in globals(): os.chdir(os.path.dirname(os.path.abspath(__file__)))
import sys, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
src=open('harm.py').read().split("# pattern D")[0]
def setup(k):
    g={}
    exec("import itertools, numpy as np\n"+src.replace("k=int(sys.argv[1])","k=%d"%k),g)
    return g
def mincorr(H,P,cls):
    n=len(P); F=H.shape[0]; s=(H@P)%2
    # vars a(n) t(F) u(1); H a - 2t = s ; sum a - 2u = cls
    c=np.concatenate([np.ones(n),np.zeros(F+1)])
    A1=np.concatenate([H,-2*np.eye(F),np.zeros((F,1))],axis=1)
    A2=np.concatenate([np.ones(n),np.zeros(F),[-2]])[None,:]
    A=np.concatenate([A1,A2]); lb=np.concatenate([s,[cls]])
    r=milp(c,constraints=LinearConstraint(A,lb,lb),integrality=np.ones(n+F+1),
           bounds=Bounds(np.zeros(n+F+1),np.concatenate([np.ones(n),np.full(F,8),[n]])))
    return round(r.fun) if r.success else None
for k in range(1,int(sys.argv[1])+1):
    g=setup(k); H=g['H'].astype(int); Q=g['Q']; n=len(Q)
    def pos(q):
        if q[0]=='b': return (8*q[1]+5,0)
        _,p,m,nn=q
        return (8*p[0]+(5 if m and nn else 7 if m else 1 if nn else 3), 8*p[1]+(8 if m and nn else 4 if (m or nn) else 0))
    ps=[pos(q) for q in Q]
    order=sorted(range(n),key=lambda i:(ps[i][1], ps[i][0] if (ps[i][1]//4)%2==0 else -ps[i][0]))
    best=None
    for t in range(1,n):
        P=np.zeros(n,dtype=int); P[order[t:]]=1
        logical_cls=(1+int(P.sum()))%2
        dl=mincorr(H,P,logical_cls)
        if dl is not None and (best is None or dl<best[0]): best=(dl,t)
    print("k",k,"d",d:=2*k+1,"min over serpentine cuts of logical-class correction",best)
