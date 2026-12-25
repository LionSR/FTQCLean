import sys; sys.path.insert(0,'.')
from sim import *
from scipy.optimize import minimize
name=sys.argv[1]; code={'steane':steane,'c422':c422,'rep3':rep3}[name]
restarts=int(sys.argv[2]); qs=[float(x) for x in sys.argv[3].split(',')]
for q in qs:
    bestv=0
    for r in range(restarts):
        p0=rng.normal(size=32)
        f=lambda p: -np.log(max(bias(code,[expm(-1j*q*herm(p))])[0],1e-300))
        res=minimize(f,p0,method='L-BFGS-B',options={'maxiter':300})
        bestv=max(bestv,np.exp(-res.fun))
    print(name,q,bestv,flush=True)
