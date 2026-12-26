import numpy as np
from functools import reduce
dq=[6,3,10,0,12,8,13]; lab={q:i for i,q in enumerate(dq)}
plaq=[{0,3,6,10},{3,6,8,12},{6,10,12,13}]
I=np.eye(2);X=np.array([[0,1],[1,0]]);Z=np.diag([1.,-1]);T=np.diag([1,np.exp(1j*np.pi/4)])
def k(ops): return reduce(np.kron,ops)
def P(xs,zs):  # labels
    return k([ (X if i in xs else I)@(Z if i in zs else I) for i in range(7)])
S=[P({lab[q] for q in p},set()) for p in plaq]+[P(set(),{lab[q] for q in p}) for p in plaq]
Pi=reduce(lambda a,b:a@b,[(np.eye(128)+s)/2 for s in S]); w,v=np.linalg.eigh(Pi); C=v[:,w>.5]
A={lab[q] for q in (3,10,12)}
F0=P({4,5,6},{5})
for name,V in (("lean T^7",k([T]*7)),("paper T_B Tdag_A",k([T.conj().T if i in A else T for i in range(7)]))):
    M=V@k([X]*7)@V.conj().T          # ideal check operator seen at the input (V^dag ... V)^? use both
    M2=V.conj().T@k([X]*7)@V
    for Mx,lbl in ((M,"VXV†"),(M2,"V†XV")):
        L=C.conj().T@Mx@C; ev,evec=np.linalg.eig(L)
        if np.linalg.norm(Mx@C-C@L)>1e-9: continue
        for e,u in zip(ev,evec.T):
            m=C@u; mp=C@np.linalg.svd(np.outer(u,np.conj(u))-np.eye(2))[0][:,0] if False else None
            # perp code vector
            perp=C@np.array([-np.conj(u[1]),np.conj(u[0])])
            out=V@F0@V.conj().T@m
            print(f"{name:18s} {lbl} eig {np.round(e,3)}: |<perp,out>|/|m| = {abs(np.vdot(perp,out))/np.linalg.norm(m):.4f}")
