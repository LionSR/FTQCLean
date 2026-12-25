import numpy as np, itertools
from common import *
exec(open('witness.py').read().split("for p0 in")[0])
v,W=witness(0.615)
names='IXYZ'
co={}
for idx in itertools.product(range(4),repeat=4):
    P=kron(*[PA[i] for i in idx]); c=np.real(np.trace(W@P))/16
    if abs(c)>1e-6: co[''.join(names[i] for i in idx)]=c
for k,c in sorted(co.items()): print(k,round(c*48,5))
# stabilizer group of J0
G=[]
for idx in itertools.product(range(4),repeat=4):
    P=kron(*[PA[i] for i in idx]); e=np.real(psi.conj()@P@psi)
    if abs(abs(e)-1)<1e-9: G.append((''.join(names[i] for i in idx),round(e)))
print("stabilizers",G)
