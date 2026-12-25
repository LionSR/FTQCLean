import numpy as np
from scipy.optimize import linprog
from common import *
st=stab_states(); print("stabilizer states",len(st))
R=[np.outer(v,v.conj()) for v in st]
atoms=[]
for name,(qx,qy) in CUTS.items():
    for rx in R:
        for ry in R:
            atoms.append(embed(rx,ry,qx,qy))
A=np.array([a.reshape(-1) for a in atoms]).T  # 256 x N complex
Aeq=np.vstack([A.real,A.imag])
def feas(p):
    J=choi(p).reshape(-1)
    b=np.concatenate([J.real,J.imag])
    r=linprog(np.zeros(Aeq.shape[1]),A_eq=Aeq,b_eq=b,bounds=(0,None),method='highs')
    return r.status==0
lo,hi=0.62,2/3

for _ in range(12):
    m=(lo+hi)/2
    f=feas(m); print(m,f,flush=True)
    if f: hi=m
    else: lo=m
print("stabilizer-product inner threshold",lo,hi)
