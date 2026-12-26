import numpy as np, sys
from scipy.optimize import minimize
rng=np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 0)
lam=float(sys.argv[1]); MEAN=sys.argv[5]; dR=int(sys.argv[3]); D=2*dR
def chi2(X,M):
    w,U=np.linalg.eigh(M); Xt=U.conj().T@X@U
    a=w[:,None]; b=w[None,:]
    if MEAN=='bkm':
        with np.errstate(divide='ignore',invalid='ignore'):
            den=np.where(np.abs(a-b)>1e-12,(a-b)/(np.log(np.maximum(a,1e-300))-np.log(np.maximum(b,1e-300))),a)
    elif MEAN=='harm':
        with np.errstate(divide='ignore',invalid='ignore'):
            den=np.where(a+b>0,2*a*b/(a+b),0)
    else:
        den=(a+b)/2
    mask=den>1e-12
    return np.real(np.sum(np.abs(Xt[mask])**2/den[mask]))
def ptA(Y):  # trace over qubit A (first factor)
    Y=Y.reshape(2,dR,2,dR); return np.einsum('iaib->ab',Y)
def dep(Y): return lam*Y+(1-lam)*np.kron(np.eye(2)/2,ptA(Y))
def state(v):
    A=(v[:D*D]+1j*v[D*D:]).reshape(D,D); r=A@A.conj().T; return r/np.trace(r)
def eta(v):
    r=state(v[:2*D*D]); s=state(v[2*D*D:])
    X=r-s; M=r+s
    c=chi2(X,M); cR=chi2(ptA(X),ptA(M)); c2=chi2(dep(X),dep(M))
    if c-cR<1e-9: return 0
    return (c2-cR)/(c-cR)
best=0
for t in range(int(sys.argv[4])):
    v=rng.normal(size=4*D*D)
    res=minimize(lambda v:-eta(v),v,method='BFGS',options={'maxiter':3000})
    best=max(best,-res.fun)
    print(MEAN,lam,'dR',dR,'restart',t,'best',best,flush=True)
print(MEAN, lam, "dR", dR, "best", best, "2l^2/(1+l)", 2*lam**2/(1+lam), "3l^2/(1+2l)", 3*lam**2/(1+2*lam))
