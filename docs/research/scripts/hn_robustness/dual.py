import numpy as np, cvxpy as cp
from hn import *
I3=np.eye(3); P0=np.diag([1.,0]); P1=np.diag([0.,1])
U=np.kron(P0,I3)+np.kron(P1,np.diag([1,1,-1.]))
dA,dB=2,3; psi=choi_vec(U,dA,dB); v=psi.reshape(-1).real; P=np.outer(v,v)
d=36
W=cp.Variable((d,d),symmetric=True); Q=cp.Variable((d,d),symmetric=True); Rm=cp.Variable((d,d),symmetric=True); Y=cp.Variable((6,6),symmetric=True)
cons=[Q>>0,Rm>>0,W==ptB(Q,dA,dB)+Rm,cp.kron(Y,np.eye(6))-W>>0,cp.trace(Y)==6]
pr=cp.Problem(cp.Maximize(-cp.trace(W@P)),cons); pr.solve(solver='SCS',eps=1e-9,max_iters=300000)
print("dual bound",pr.value)
np.set_printoptions(precision=3,suppress=True)
print("Y",np.round(Y.value,4))
print("eig Q",np.round(np.linalg.eigvalsh(Q.value),4)); print("eig R",np.round(np.linalg.eigvalsh(Rm.value),4))
print("eig YI-W",np.round(np.linalg.eigvalsh(np.kron(Y.value,np.eye(6))-W.value),4))
print("R exact",2*np.sqrt(2)/3)
