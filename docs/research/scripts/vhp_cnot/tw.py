import numpy as np, itertools, sympy as sp
from scipy.optimize import linprog
exec(open('ub3.py').read().split("atoms=[];labs=[]")[0])
I2=np.eye(2); Xm=np.array([[0,1],[1,0]]); Zm=np.diag([1.,-1]); Ym=np.array([[0,-1j],[1j,0]])
# 4-qubit Pauli in Lean bit order: matrix with index t = bits (t0,t1,t2,t3), t0 most significant (B ordering)
def pauli(xs,zs):
    M=np.zeros((16,16),complex)
    for s in B:
        t=tuple((s[k]+xs[k])%2 for k in range(4))
        M[idx[t],idx[s]]=(-1)**sum(zs[k]*s[k] for k in range(4))
    return M
psi=psiz/2
G=[]
for xs in itertools.product([0,1],repeat=4):
    for zs in itertools.product([0,1],repeat=4):
        P=pauli(xs,zs)
        for ph in [1,1j,-1,-1j]:
            Q=ph*P
            if np.allclose(Q@psi,psi): G.append((xs,zs,ph,Q))
print("|G|",len(G))
def twvec(M): return np.array([np.trace(g[3].conj().T@M) for g in G]).real
atoms=[];labs=[]
for cut in CUTS:
    for i,a in enumerate(st):
        for j,b in enumerate(st):
            v=tuple(np.round(twvec(prod(cut,a,b)),8))
            atoms.append(v); labs.append((cut,i,j))
uniq={}
for v,l in zip(atoms,labs): uniq.setdefault(v,l)
V=np.array(list(uniq.keys())).T; L=list(uniq.values()); print("twirled atoms",V.shape[1])
ps=(8-2*np.sqrt(6))/5
tgt=twvec(J(ps))
r=linprog(np.zeros(V.shape[1]),A_eq=V,b_eq=tgt,bounds=(0,None),method='highs-ds')
print(r.status); sup=[k for k in range(V.shape[1]) if r.x[k]>1e-10]; print("support",len(sup),[L[k] for k in sup])
# exact solve
s6=sp.sqrt(6); pse=(8-2*s6)/5
tgt_e=[]
for g in G:
    # coefficient tr(g^dag J) exactly: compute numerically then match a+b*sqrt6 via p polynomial
    pass
Vs=sp.Matrix(V[:,sup].round().astype(int))
pp=sp.symbols('p')
# J coefficients as polynomial in p: evaluate at 3 points to fit quadratic exactly (rational)
def coeffs_poly():
    rows=[]
    for g in G:
        vals=[np.trace(g[3].conj().T@J(x)).real for x in (0.0,0.5,1.0)]
        c=np.polyfit([0,0.5,1],vals,2)
        rows.append([sp.nsimplify(round(cc,10)) for cc in c])
    return rows
cp_=coeffs_poly()
tg=sp.Matrix([c[0]*pse**2+c[1]*pse+c[2] for c in cp_])
sol=Vs.solve_least_squares(tg) if Vs.shape[0]!=Vs.shape[1] else Vs.LUsolve(tg)
sol=sp.simplify(sol); print([sp.nsimplify(x) for x in sol])
print("residual",sp.simplify(Vs*sol-tg).T)
import pickle; pickle.dump((G,[L[k] for k in sup],[str(sp.nsimplify(x)) for x in sol]),open('tw.pkl','wb'))
