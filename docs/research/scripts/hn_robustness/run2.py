from hn import *
import numpy as np, time
for (dA,dB) in [(2,3)]:
    for k in range(4):
        U=unitary_group.rvs(dA*dB,random_state=10+k)
        psi=choi_vec(U,dA,dB); t0=time.time()
        r=R_state(psi,dA,dB)[0]; g=float(Rg_ppt(psi,dA,dB))
        print(dA,dB,"rand",k,"R",round(r,6),"Rg_ppt",round(g,6),"gap",round(g-r,6),round(time.time()-t0,1),"s",flush=True)
