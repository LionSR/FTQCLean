import numpy as np, itertools
I=np.eye(2); X=np.array([[0,1],[1,0]]);Y=np.array([[0,-1j],[1j,0]]);Z=np.diag([1,-1]).astype(complex)
H=np.array([[1,1],[1,-1]])/np.sqrt(2); S=np.diag([1,1j])
rho=(I+(X+Y+Z)/np.sqrt(3))/2; w,v=np.linalg.eigh(rho); T0=v[:,1]; T1=v[:,0]
def kron(*a):
    r=np.array([[1]]);
    for x in a: r=np.kron(r,x)
    return r
def canon(M):
    v=M.flatten(); k=np.argmax(np.abs(v)>1e-9); M=M/(v[k]/abs(v[k])); return tuple(np.round(M.flatten(),5))
def cliff(n):
    gens=[]
    for i in range(n):
        for g in (H,S):
            gens.append(kron(*[g if j==i else I for j in range(n)]))
    for i in range(n-1):
        P0=np.diag([1,0]);P1=np.diag([0,1])
        gens.append(kron(*[P0 if j==i else I for j in range(n)])+kron(*[P1 if j==i else (X if j==i+1 else I) for j in range(n)]))
    seen={canon(np.eye(2**n)):np.eye(2**n)}; fr=[np.eye(2**n)]
    while fr:
        nf=[]
        for M in fr:
            for g in gens:
                N=g@M;c=canon(N)
                if c not in seen: seen[c]=N; nf.append(N)
        fr=nf
    return list(seen.values())
def paulis(n):
    return [(lab,kron(*[dict(I=I,X=X,Y=Y,Z=Z)[c] for c in lab])) for lab in itertools.product("IXYZ",repeat=n) if set(lab)!={"I"}]
for n in (1,2):
    C=cliff(n); Ps=paulis(n); print(n,len(C))
    for v in itertools.product([0,1],repeat=n):
        st=kron(*[(T0 if b==0 else T1).reshape(2,1) for b in v]).flatten()
        fix=[K for K in C if abs(abs(np.vdot(st,K@st))-1)<1e-8]
        hits=[]
        for K in fix:
            for lab,P in Ps:
                if np.allclose(K@P@K.conj().T,-P,atol=1e-8): hits.append(lab)
        print("v",v,"stabilizing cliffords",len(fix),"sign-flipped paulis",sorted(set(hits))[:10])
