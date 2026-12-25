import numpy as np, itertools
from scipy.optimize import linprog
exec(open('ub3.py').read().split("atoms=[];labs=[]")[0])
atoms=[];labs=[]
for i,a in enumerate(st):
    for j,b in enumerate(st):
        atoms.append(prod('sep',a,b).reshape(-1)); labs.append((i,j))
Am=np.array(atoms).T; Aeq=np.vstack([Am.real,Am.imag])
b=np.concatenate([D3A.reshape(-1),np.zeros(256)])
# minimize number via vertex
r=linprog(np.zeros(Aeq.shape[1]),A_eq=Aeq,b_eq=b,bounds=(0,None),method='highs-ds')
print(r.status)
for k in np.where(r.x>1e-9)[0]:
    i,j=labs[k]; print(np.round(r.x[k],4), np.round(st[i],2), np.round(st[j],2))
