import os  # read sibling scripts from this folder
if "__file__" in globals(): os.chdir(os.path.dirname(os.path.abspath(__file__)))
import sys, itertools, numpy as np
src=open('harm.py').read().split("def kernel_in")[0]
k=int(sys.argv[1]); wmax=int(sys.argv[2])
g={}; exec("import itertools, numpy as np\n"+src.replace("k=int(sys.argv[1])","k=%d"%k),g)
H=g['H']; Hr=g['Hr']; Dv=g['Dv']; Q=g['Q']; n=len(Q)
# code basis: |0_L> = sum_{x in rowspace} |x>, |1_L> = X^all |0_L>
rk=Hr.shape[0]; dim=2**n
def idx_of(x): return int(''.join(map(str,x)),2)
zero=np.zeros(dim,complex)
for mask in range(1<<rk):
    x=np.zeros(n,dtype=np.uint8)
    for i in range(rk):
        if mask>>i&1: x^=Hr[i]
    zero[idx_of(x)]=1
zero/=np.linalg.norm(zero); one=zero[::-1].copy()   # X on all qubits reverses the index
w8=np.exp(1j*np.pi/4)
def F(q):  # U X U^dagger: (0,1)=w^-1,(1,0)=w if q not in D, swapped if in D
    a,b=(np.conj(w8),w8) if not Dv[q] else (w8,np.conj(w8))
    return np.array([[0,a],[b,0]])
def apply1(v,q,M):
    t=v.reshape([2]*n); t=np.moveaxis(np.tensordot(M,t,axes=([1],[q])),0,q); return t.reshape(-1)
def applyE(v,P):
    for q in range(n):
        if P[q]: v=apply1(v,q,F(q))
    return v
allP=np.ones(n,dtype=np.uint8)
M0=applyE(zero,allP); M1=applyE(one,allP)
Mb=np.array([[zero.conj()@M0, zero.conj()@M1],[one.conj()@M0, one.conj()@M1]])
ev,evec=np.linalg.eigh((Mb+Mb.conj().T)/2)
print("logical M eigenvalues",np.round(ev,6))
psiL=evec[:,np.argmax(ev)]; perpL=evec[:,np.argmin(ev)]
psi=psiL[0]*zero+psiL[1]*one; perp=perpL[0]*zero+perpL[1]*one
assert np.allclose(applyE(psi,allP),psi)
def pos(q):
    if q[0]=='b': return (8*q[1]+5,0)
    _,p,m,nn=q
    return (8*p[0]+(5 if m and nn else 7 if m else 1 if nn else 3), 8*p[1]+(8 if m and nn else 4 if (m or nn) else 0))
ps=[pos(q) for q in Q]
order=sorted(range(n),key=lambda i:(ps[i][1], ps[i][0] if (ps[i][1]//4==0 or (ps[i][1]//4)%2==1) else -ps[i][0]))
def harmful_with(u,W):
    # partial trace of |u><perp| over complement of W nonzero?
    rest=[q for q in range(n) if q not in W]
    U=np.transpose(u.reshape([2]*n),list(W)+rest).reshape(2**len(W),-1)
    V=np.transpose(perp.reshape([2]*n),list(W)+rest).reshape(2**len(W),-1)
    return np.abs(U@V.conj().T).max()>1e-9
TS=[int(x) for x in sys.argv[3].split(",")] if len(sys.argv)>3 else range(1,n)
for t in TS:
    P=np.zeros(n,dtype=np.uint8); P[order[t:]]=1
    u=applyE(psi,P)
    found=None
    for w in range(0,wmax+1):
        for W in itertools.combinations(range(n),w):
            if harmful_with(u,W): found=(w,W); break
        if found: break
    print("cut",t,"|P|",int(P.sum()),"least |W| making it harmful:",found[0] if found else ">%d"%wmax, flush=True)
