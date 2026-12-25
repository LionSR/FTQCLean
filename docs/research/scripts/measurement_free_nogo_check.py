# channels rho -> tr_anc U (rho x sigma) U^dagger on one qubit
import numpy as np, itertools, random
rng=np.random.default_rng(1); random.seed(1)
I=np.eye(2);X=np.array([[0,1],[1,0]]);Z=np.diag([1,-1]);Y=1j*X@Z
H=(X+Z)/2**.5;S=np.diag([1,1j]);P=[I,X,Y,Z]
def kron(*a):
    r=np.eye(1)
    for m in a:r=np.kron(r,m)
    return r
n=3
def one(g,j):return kron(*[g if k==j else I for k in range(n)])
def ctl(c,t):
    p0,p1=np.diag([1,0]),np.diag([0,1])
    return kron(*[p0 if k==c else I for k in range(n)])+kron(*[p1 if k==c else (X if k==t else I) for k in range(n)])
def cl():
    U=np.eye(2**n)
    for _ in range(40):
        a,b=random.sample(range(n),2)
        U=random.choice([one(H,a),one(S,a),ctl(a,b)])@U
    return U
def mono():return np.diag(np.exp(2j*np.pi*rng.random(2**n)))@np.eye(2**n)[rng.permutation(2**n)]
def sig():
    A=rng.normal(size=(4,4))+1j*rng.normal(size=(4,4));A=A@A.conj().T;return A/np.trace(A)
def ptm(U,s):
    R=np.zeros((4,4))
    for i,Q in enumerate(P):
        E=U.conj().T@np.kron(Q,np.eye(4))@U
        for j,R0 in enumerate(P):R[i,j]=(np.trace(E@np.kron(R0,s))/2).real
    return R
T=np.diag([1,np.exp(1j*np.pi/4)])
def gate(G):return np.array([[np.trace(Q@G@R0@G.conj().T).real/2 for R0 in P] for Q in P])
bad=0;d=9
for _ in range(3000):
    R=ptm(cl(),sig()); bad+= (np.abs(R)>1e-9).sum(1).max()>1
    d=min(d,np.linalg.norm((R-gate(T))[1:3,1:],axis=1).max())
print("Clifford: rows with >1 entry",bad,"min row distance to T",d,">= 0.7071")
m=0
for _ in range(3000):
    R=ptm(mono(),sig()); m=max(m,abs(R[3,1]))
print("monomial: max |coefficient of X in E*(Z)|",m,"(Hadamard needs 1)")
