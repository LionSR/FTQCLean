from hn import *
import numpy as np
# sanity: CNOT
CN=np.eye(4)[[0,1,3,2]]
psi=choi_vec(CN,2,2); print("CNOT R",R_state(psi,2,2)[0],"Rg_ppt",Rg_ppt(psi,2,2),"noTP",Rg_ppt(psi,2,2,False))
rng=np.random.default_rng(0)
for k in range(3):
    U=unitary_group.rvs(4,random_state=k)
    psi=choi_vec(U,2,2); print("rand 2x2",R_state(psi,2,2)[0],Rg_ppt(psi,2,2))
