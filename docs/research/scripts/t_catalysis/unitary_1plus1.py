import numpy as np, itertools
H=np.array([[1,1],[1,-1]])/np.sqrt(2); S=np.diag([1,1j]); I=np.eye(2)
CN=np.array([[1,0,0,0],[0,1,0,0],[0,0,0,1],[0,0,1,0]])
gens=[np.kron(H,I),np.kron(I,H),np.kron(S,I),np.kron(I,S),CN]
def canon(M):
    v=M.flatten(); k=np.argmax(np.abs(v)>1e-9); M=M/(v[k]/abs(v[k])); return tuple(np.round(M.flatten(),6))
seen={canon(np.eye(4)):np.eye(4)}; frontier=[np.eye(4)]
while frontier:
    nf=[]
    for M in frontier:
        for g in gens:
            N=g@M; c=canon(N)
            if c not in seen: seen[c]=N; nf.append(N)
    frontier=nf
cl=list(seen.values()); print(len(cl))
# BK T-type state: Bloch vector (1,1,1)/sqrt3
b=np.array([1,1,1])/np.sqrt(3)
X=np.array([[0,1],[1,0]]);Y=np.array([[0,-1j],[1j,0]]);Z=np.diag([1,-1])
rho=(I+b[0]*X+b[1]*Y+b[2]*Z)/2; w,v=np.linalg.eigh(rho); T=v[:,1]
Pp=np.eye(2)-np.outer(T,T.conj())
cl1=[]  # single-qubit cliffords
seen1={}
fr=[np.eye(2)]; seen1[canon(np.eye(2))]=np.eye(2)
while fr:
    nf=[]
    for M in fr:
        for g in [H,S]:
            N=g@M;c=canon(N)
            if c not in seen1: seen1[c]=N; nf.append(N)
    fr=nf
cl1=list(seen1.values())
def bloch(psi):
    r=np.outer(psi,psi.conj()); return np.real([np.trace(r@P) for P in (X,Y,Z)])
found=0
for C in cl:
    A=np.kron(I,Pp)@C@np.kron(I,T.reshape(2,1))  # 4x2 : a -> (I⊗P⊥)C(a⊗T)
    u,s,vh=np.linalg.svd(A)
    null=[vh[i].conj() for i in range(2) if s[i]<1e-9]
    if len(null)==1:
        a=null[0]; out=np.kron(I,T.conj().reshape(1,2))@C@np.kron(a,T); bb=out/np.linalg.norm(out)
        ba,bo=bloch(a),bloch(bb)
        # trivial if bo equals Clifford image of ba (single-qubit Clifford acts by signed perms)
        triv=any(np.allclose(bloch(K@a),bo,atol=1e-6) for K in cl1)
        if not triv:
            found+=1
            if found<=5: print("a",np.round(ba,4),"->",np.round(bo,4))
    elif len(null)==2:
        pass
print("nontrivial",found)
