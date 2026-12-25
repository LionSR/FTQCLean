import numpy as np, cvxpy as cp
from common import *
def ptx(X,qs):
    for q in qs: X=cp.partial_transpose(X,dims=[2,2,2,2],axis=q)
    return X
cuts=[[1,3],[1,2],[2,3]]   # transposed side of each cut
def witness(p0):
    J=np.real(choi(p0))
    W=cp.Variable((16,16),symmetric=True)
    cons=[cp.trace(W)==1]
    for c in cuts:
        P=cp.Variable((16,16),symmetric=True); Q=cp.Variable((16,16),symmetric=True)
        cons+=[P>>0,Q>>0,W==P+ptx(Q,c)]
    pr=cp.Problem(cp.Minimize(cp.trace(W@J)),cons); pr.solve(solver='SCS',eps=1e-10,max_iters=500000)
    return pr.value,W.value
for p0 in [0.60,0.615,0.62]:
    v,W=witness(p0); print(p0,v)
np.save('W.npy',W)
v,W=witness(0.615)
f=lambda p: np.trace(W@np.real(choi(p)))
from scipy.optimize import brentq
print("witness root",brentq(f,0.5,0.7))
print("W eigs",np.round(np.linalg.eigvalsh(W),4))
