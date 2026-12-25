import numpy as np, cvxpy as cp
from scipy.stats import unitary_group
def choi_vec(U,dA,dB):
    # order: A', B' (refs), A, B (outputs); vector psi[a',b',a,b] = U[(a,b),(a',b')]/sqrt(dAdB)
    d=dA*dB; psi=np.zeros((dA,dB,dA,dB),complex)
    for ap in range(dA):
        for bp in range(dB):
            col=U[:,ap*dB+bp].reshape(dA,dB)
            psi[ap,bp]=col
    return psi/np.sqrt(d)
def R_state(psi,dA,dB):
    # cut (A' A) : (B' B)
    M=psi.transpose(0,2,1,3).reshape(dA*dA,dB*dB)
    s=np.linalg.svd(M,compute_uv=False)
    return s.sum()**2-1, s
def ptB(X,dA,dB):
    # X on (A',B',A,B) order flattened; transpose B' and B (the BB' side)
    dims=[dA,dB,dA,dB]
    return cp.partial_transpose(cp.partial_transpose(X,dims=dims,axis=1),dims=dims,axis=3)
def ptr_out(X,dA,dB):
    # trace out A,B (axes 2,3) -> refs
    dims=[dA,dB,dA,dB]
    Y=cp.partial_trace(X,dims=dims,axis=3)
    return cp.partial_trace(Y,dims=[dA,dB,dA],axis=2)
def Rg_ppt(psi,dA,dB,tp=True):
    d=(dA*dB)**2; v=psi.reshape(-1); P=np.outer(v,v.conj())
    S=cp.Variable((d,d),hermitian=True); t=cp.Variable()
    # S = t*sigma (unnormalized), trace t
    cons=[S>>0, ptB(P+S,dA,dB)>>0]
    if tp: cons+=[ptr_out(S,dA,dB)==t*np.eye(dA*dB)/(dA*dB)]
    else: cons+=[cp.real(cp.trace(S))==t]
    pr=cp.Problem(cp.Minimize(t),cons); pr.solve(solver='SCS',eps=1e-8,max_iters=200000)
    return t.value
