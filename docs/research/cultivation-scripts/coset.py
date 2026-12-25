import os  # read sibling scripts from this folder
if "__file__" in globals(): os.chdir(os.path.dirname(os.path.abspath(__file__)))
import sys, numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
src=open('harm.py').read().split("# pattern D")[0]
for k in range(1,int(sys.argv[1])+1):
    g={'sys':type('S',(),{'argv':['',str(k)]})}
    exec("import itertools, numpy as np\n"+src.replace("k=int(sys.argv[1])","k=%d"%k),g)
    H=g['H'].astype(int); Q=g['Q']; n=len(Q)
    def pos(q):
        if q[0]=='b': return 0
        _,p,m,nn=q; return 8*p[1]+(8 if m and nn else 4 if (m or nn) else 0)
    P=np.array([1 if pos(q)!=0 else 0 for q in Q])
    s=(H@P)%2; F=H.shape[0]
    # variables a (n binary), t (F integer): H a - 2 t = s
    c=np.concatenate([np.ones(n),np.zeros(F)])
    A=np.concatenate([H,-2*np.eye(F)],axis=1)
    res=milp(c,constraints=LinearConstraint(A,s,s),integrality=np.ones(n+F),
             bounds=Bounds(np.zeros(n+F),np.concatenate([np.ones(n),np.full(F,8)])))
    print("k",k,"d",2*k+1,"syndrome weight",int(s.sum()),"min correction",round(res.fun))
