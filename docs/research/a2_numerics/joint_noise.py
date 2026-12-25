import numpy as np, sys
from scipy.optimize import minimize
lam=float(sys.argv[1]); dR=int(sys.argv[2]); dA=4; D=dA*dR
def Q(X,M):
    w,U=np.linalg.eigh(M); Xt=U.conj().T@X@U
    den=(w[:,None]+w[None,:])/2; m=den>1e-13
    return np.real(np.sum(np.abs(Xt[m])**2/den[m]))
def depq(Y,which):  # depolarize qubit 'which' (0 or 1) of A=qubit⊗qubit, R last
    Y=Y.reshape(2,2,dR,2,2,dR)
    if which==0:
        tr=np.einsum('ibrijs->brjs',Y); T=np.einsum('ik,brjs->ibrkjs',np.eye(2)/2,tr)
    else:
        tr=np.einsum('airajs->irjs',Y); T=np.einsum('ak,irjs->iarjks',np.eye(2)/2,tr)
    return (lam*Y+(1-lam)*T).reshape(D,D)
def ptAB(Y): return np.einsum('abrabs->rs',Y.reshape(2,2,dR,2,2,dR))
def state(v):
    A=(v[:D*D]+1j*v[D*D:]).reshape(D,D); r=A@A.conj().T; return r/np.trace(r)
def zeta(v):
    r=state(v[:2*D*D]); s=state(v[2*D*D:]); X=r-s; M=r+s
    c=Q(X,M); cR=Q(ptAB(X),ptAB(M)); X2=depq(depq(X,0),1); M2=depq(depq(M,0),1); c2=Q(X2,M2)
    return (c2-cR)/(c-cR) if c-cR>1e-9 else 0
rng=np.random.default_rng(int(sys.argv[3])); bv=0
for t in range(int(sys.argv[4])):
    v=rng.normal(size=4*D*D)
    r=minimize(lambda v:-zeta(v),v,method='BFGS',options={'maxiter':2000})
    bv=max(bv,-r.fun); print(t,bv,flush=True)
eta=3*lam**2/(1+2*lam); print('lam',lam,'zeta',bv,'2eta-eta^2',2*eta-eta**2,'2eta',2*eta)
