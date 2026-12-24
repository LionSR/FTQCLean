import numpy as np,sys,time
from scipy.optimize import minimize
seed,dC,l=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]); rng=np.random.default_rng(seed); n=2*dC
def lg(M):
    w,v=np.linalg.eigh(M); return (v*np.log(np.maximum(w,1e-15)))@v.conj().T
D=lambda a,b:np.trace(a@(lg(a)-lg(b))).real
tr=lambda Z:Z[:dC,:dC]+Z[dC:,dC:]
N=lambda Z:l*Z+(1-l)*np.kron(np.eye(2)/2,tr(Z))
def st(x):
    a=(x[:n*n]+1j*x[n*n:]).reshape(n,n); m=a@a.conj().T; return m/np.trace(m).real*(1-1e-5)+1e-5*np.eye(n)/n
def f(x):
    a,b=st(x[:2*n*n]),st(x[2*n*n:]); c=D(tr(a),tr(b)); den=D(a,b)-c
    return 0 if den<1e-4 else -(D(N(a),N(b))-c)/den
best=0;t=time.time()
while time.time()-t<40:
    r=minimize(f,rng.normal(size=4*n*n),method='L-BFGS-B',options=dict(maxiter=60)); best=max(best,-r.fun)
print(dC,l,"best ratio",round(best,4),"4l2/(1+3l)=",round(4*l*l/(1+3*l),4),"3l2/(1+2l)=",round(3*l*l/(1+2*l),4),"l=",l)
