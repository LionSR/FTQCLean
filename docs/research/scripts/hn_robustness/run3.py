from hn import *
import numpy as np
w=np.exp(2j*np.pi/3)
X3=np.roll(np.eye(3),1,axis=0); Z3=np.diag([1,w,w*w]); I3=np.eye(3); I2=np.eye(2)
P0=np.diag([1,0]); P1=np.diag([0,1])
def test(name,U,dA,dB):
    psi=choi_vec(U,dA,dB); r,s=R_state(psi,dA,dB); g=float(Rg_ppt(psi,dA,dB)); g0=float(Rg_ppt(psi,dA,dB,False))
    print(f"{name}: R={r:.6f} Rg_ppt={g:.6f} gap={g-r:.6f} noTP={g0:.6f} schmidt={np.round(s[s>1e-9],4)}",flush=True)
test("CX3 (qubit ctrl shift)",np.kron(P0,I3)+np.kron(P1,X3),2,3)
test("CZ3 (qubit ctrl Z3)",np.kron(P0,I3)+np.kron(P1,Z3),2,3)
test("c-diag(1,1,-1)",np.kron(P0,I3)+np.kron(P1,np.diag([1,1,-1])),2,3)
test("c-diag(1,-1,-1)",np.kron(P0,I3)+np.kron(P1,np.diag([1.,-1,-1])),2,3)
test("c-diag(1,i,-1)",np.kron(P0,I3)+np.kron(P1,np.diag([1,1j,-1])),2,3)
P=[np.diag(e) for e in np.eye(3)]
SUM=sum(np.kron(P[k],np.linalg.matrix_power(X3,k)) for k in range(3))
test("SUM 3x3",SUM,3,3)
