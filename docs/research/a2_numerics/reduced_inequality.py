import numpy as np, sys
from scipy.optimize import minimize
lam=float(sys.argv[1]); dR=int(sys.argv[2]); D=2*dR
rng=np.random.default_rng(int(sys.argv[3]))
def Q(X,M):
    w,U=np.linalg.eigh(M); Xt=U.conj().T@X@U
    den=(w[:,None]+w[None,:])/2
    if np.min(den)<1e-12: return np.inf
    return np.real(np.sum(np.abs(Xt)**2/den))
def ptA(Y): return np.einsum('iaib->ab',Y.reshape(2,dR,2,dR))
def tw(Y): return np.kron(np.eye(2)/2,ptA(Y))
def herm(v,n):
    A=(v[:n*n]+1j*v[n*n:2*n*n]).reshape(n,n); return (A+A.conj().T)/2
def ratio(v):
    A=(v[:D*D]+1j*v[D*D:2*D*D]).reshape(D,D); M=A@A.conj().T; M/=np.trace(M)
    Dm=herm(v[2*D*D:],D); Dm=Dm-tw(Dm)
    q1=Q(Dm,M)
    if not np.isfinite(q1) or q1<1e-12: return 0
    return lam**2*Q(Dm,lam*M+(1-lam)*tw(M))/q1
best=0
for t in range(int(sys.argv[4])):
    v=rng.normal(size=4*D*D)
    r=minimize(lambda v:-ratio(v),v,method='BFGS',options={'maxiter':3000})
    best=max(best,-r.fun)
print(lam,dR,"best",best,"2l^2/(1+l)",2*lam**2/(1+lam),"3l^2/(1+2l)",3*lam**2/(1+2*lam))
