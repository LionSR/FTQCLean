import os  # read sibling scripts from this folder
if "__file__" in globals(): os.chdir(os.path.dirname(os.path.abspath(__file__)))
import sys, numpy as np
exec(open('serp.py').read().split("for k in range")[0])
for k in range(1,int(sys.argv[1])+1):
    g=setup(k); H=g['H'].astype(int); Q=g['Q']; n=len(Q); d=2*k+1
    def pos(q):
        if q[0]=='b': return (8*q[1]+5,0)
        _,p,m,nn=q
        return (8*p[0]+(5 if m and nn else 7 if m else 1 if nn else 3), 8*p[1]+(8 if m and nn else 4 if (m or nn) else 0))
    ps=[pos(q) for q in Q]
    order=sorted(range(n),key=lambda i:(ps[i][1], ps[i][0] if (ps[i][1]//4)%2==0 else -ps[i][0]))
    res=[]
    for t in range(1,n):
        P=np.zeros(n,dtype=int); P[order[t:]]=1
        m=min(int(P.sum()),n-int(P.sum()))
        dx=min(x for x in (mincorr(H,P,0),mincorr(H,P,1)) if x is not None)
        res.append((t,m,dx))
    # attack lower bound per cut: 1 + R + dx ; but also trivially the equivalent data weight m
    worst=min(res,key=lambda r:r[2] if r[1]>=d-1 else 10**9)
    print("k",k,"d",d,"min dX over cuts with min(|P|,|Pc|)>=d-1:",worst, "min dX overall:",min(r[2] for r in res),flush=True)
