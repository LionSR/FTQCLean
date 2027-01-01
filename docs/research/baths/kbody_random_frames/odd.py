import numpy as np, itertools, sys
rng=np.random.default_rng(1)
def O(A,B):
    # overlap of edge sets: sum over edges e of A, e' of B sharing a vertex (unordered edges, x<y)
    m=A.shape[0]; s=0.0
    EA=[(x,y,A[x,y]) for x in range(m) for y in range(x+1,m) if A[x,y]>0]
    EB=[(x,y,B[x,y]) for x in range(m) for y in range(x+1,m) if B[x,y]>0]
    for (a,b,c) in EA:
        for (p,q,d) in EB:
            if {a,b}&{p,q}: s+=c*d
    return s
worst=0
for t in range(3000):
    m=rng.integers(3,8); Ms=[]
    for k in range(3):
        M=rng.random((m,m))*(rng.random((m,m))<rng.uniform(0.2,1)); M=np.triu(M,1); M=M+M.T; Ms.append(M)
    tr=np.trace(Ms[0]@Ms[1]@Ms[2])/8  # quadratic forms x^T M x/2 -> c(x,y)=M(x,y)
    b=np.sqrt(O(Ms[0],Ms[1])*O(Ms[1],Ms[2])*O(Ms[2],Ms[0]))
    if b>0:
        r=np.trace(Ms[0]@Ms[1]@Ms[2])/b
        if r>worst: worst=r; print(m, round(r,4))
print("worst tr/sqrt(O O O):",worst)
