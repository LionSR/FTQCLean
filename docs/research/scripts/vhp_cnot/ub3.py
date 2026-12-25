import numpy as np, itertools
from scipy.optimize import linprog
from common import stab_states
B=list(itertools.product([0,1],repeat=4)); idx={b:i for i,b in enumerate(B)}
B2=list(itertools.product([0,1],repeat=2)); idx2={b:i for i,b in enumerate(B2)}
psiz=np.array([1. if (t[2]==t[0] and t[3]==(t[1]+t[0])%2) else 0 for t in B])
A=np.outer(psiz,psiz)/4
def D(M,j):
    out=np.zeros((16,16))
    for t in B:
        for s in B:
            if t[j]!=s[j]: continue
            tot=0
            for x in (0,1):
                tt=list(t); ss=list(s); tt[j]=x; ss[j]=x; tot+=M[idx[tuple(tt)],idx[tuple(ss)]]
            out[idx[t],idx[s]]=tot/2
    return out
D2A=D(A,2); D3A=D(A,3); C=D(D3A,2)
def J(p): return (1-p)**2*A+p*(1-p)*(D2A+D3A)+p**2*C
CUTS={'sep':((0,2),(1,3)),'swap':((0,3),(1,2)),'EB':((0,1),(2,3))}
st=[v/ (v[np.argmax(np.abs(v)>1e-9)]/abs(v[np.argmax(np.abs(v)>1e-9)])) for v in stab_states()]
# integerize: scale so entries in {0,±1,±i}
def integ(v):
    m=np.max(np.abs(v)); return np.round(v/m)
st=[integ(v) for v in st]
def prod(cut,a,b):
    X,Y=CUTS[cut]; ra=np.outer(a,a.conj())/np.vdot(a,a).real; rb=np.outer(b,b.conj())/np.vdot(b,b).real
    M=np.zeros((16,16),complex)
    for t in B:
        for s in B:
            M[idx[t],idx[s]]=ra[idx2[(t[X[0]],t[X[1]])],idx2[(s[X[0]],s[X[1]])]]*rb[idx2[(t[Y[0]],t[Y[1]])],idx2[(s[Y[0]],s[Y[1]])]]
    return M
atoms=[];labs=[]
for cut in CUTS:
    for i,a in enumerate(st):
        for j,b in enumerate(st):
            atoms.append(prod(cut,a,b).reshape(-1)); labs.append((cut,i,j))
Am=np.array(atoms).T; Aeq=np.vstack([Am.real,Am.imag])
def solve(p,method='highs-ds'):
    Jn=J(p).reshape(-1); b=np.concatenate([Jn,np.zeros(256)])
    return linprog(np.zeros(Aeq.shape[1]),A_eq=Aeq,b_eq=b,bounds=(0,None),method=method)
ps=(8-2*np.sqrt(6))/5
for d in [1e-6,1e-8,0]:
    r=solve(ps+d); print(d,r.status)
r=solve(ps+1e-9)
sup=np.where(r.x>1e-12)[0]; print("support",len(sup))
import pickle; pickle.dump((st,labs,sup,r.x),open('ub3.pkl','wb'))
