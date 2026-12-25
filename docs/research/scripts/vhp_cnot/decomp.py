import numpy as np, itertools
from scipy.optimize import linprog
from common import *
ps=(8-2*np.sqrt(6))/5
st=stab_states(); R=[np.outer(v,v.conj()) for v in st]
atoms=[];lab=[]
for name,(qx,qy) in CUTS.items():
    for i,rx in enumerate(R):
        for j,ry in enumerate(R):
            atoms.append(embed(rx,ry,qx,qy)); lab.append((name,i,j))
A=np.array([a.reshape(-1) for a in atoms]).T; Aeq=np.vstack([A.real,A.imag])
J=choi(ps+1e-9).reshape(-1); b=np.concatenate([J.real,J.imag])
r=linprog(np.zeros(A.shape[1]),A_eq=Aeq,b_eq=b,bounds=(0,None),method='highs-ds')
print(r.status)
x=r.x; idx=np.where(x>1e-9)[0]; print("atoms used",len(idx))
from collections import Counter
print(Counter(lab[k][0] for k in idx))
print(sorted(set(np.round(x[idx],6))))
# witness in Pauli basis
W=np.load('W.npy') if False else None
