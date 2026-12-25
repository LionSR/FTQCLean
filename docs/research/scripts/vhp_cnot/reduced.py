import numpy as np, itertools
from scipy.optimize import linprog
from common import *
names='IXYZ'
G=[];Gm=[]
for idx in itertools.product(range(4),repeat=4):
    P=kron(*[PA[i] for i in idx]); e=np.real(psi.conj()@P@psi)
    if abs(abs(e)-1)<1e-9: G.append(''.join(names[i] for i in idx)); Gm.append(P)
st=stab_states(); R=[np.outer(v,v.conj()) for v in st]
vecs={}; 
for name,(qx,qy) in CUTS.items():
    for i,rx in enumerate(R):
        for j,ry in enumerate(R):
            M=embed(rx,ry,qx,qy); t=tuple(int(round(np.real(np.trace(P@M)))) for P in Gm)
            vecs.setdefault(t,(name,i,j))
V=np.array(list(vecs.keys())).T; print("distinct twirled atoms",V.shape[1])
def target(p): J=choi(p); return np.array([np.real(np.trace(P@J)) for P in Gm])
ps=(8-2*np.sqrt(6))/5
print(dict(zip(G,np.round(target(ps),4))))
def solve(p,obj=None):
    c=np.zeros(V.shape[1]) if obj is None else obj
    return linprog(c,A_eq=V,b_eq=target(p),bounds=(0,None),method='highs-ds')
r=solve(ps+1e-12); print(r.status)
x=r.x; idx=np.where(x>1e-10)[0]
for k in idx: print(list(vecs.values())[k], np.round(x[k],6), list(vecs.keys())[k])
