import sys,random
src=open('planar.py').read().split("kk=plane_kernel(0)")[0]
exec(src)
from math import comb
kk=plane_kernel(0)
rng=random.Random(1); vecs=list(kk)
for it in range(20000):
    i=rng.randrange(len(vecs)); j=rng.randrange(len(vecs))
    if i!=j and popc(vecs[i]^vecs[j])<popc(vecs[i]): vecs[i]^=vecs[j]
vecs.sort(key=popc)
def ab_poly(v,qt):
    # pattern on plane x=0 for qubit type qt, positions (y,z) -> exponents (k,l)=(-y,-z) mod L in a=ybar,b=zbar
    P=set()
    for i in range(NQ):
        if v>>i&1 and i%2==qt:
            s=i//2; x=s//(L*L); y=(s//L)%L; z=s%L
            P.add(((-y)%L,(-z)%L))
    Q={}
    for (k,l) in P:
        for i_ in range(k+1):
            if comb(k,i_)%2==0: continue
            for j_ in range(l+1):
                if comb(l,j_)%2: Q[(i_,j_)]=Q.get((i_,j_),0)^1
    return sorted(k for k,c in Q.items() if c)
seen=set()
for v in vecs[:31]:
    q2=ab_poly(v,1); q1=ab_poly(v,0)
    key=tuple(q2)
    if key in seen: continue
    seen.add(key)
    print("w",popc(v),"e2 in A,B:",q2[:12], "...(%d terms)"%len(q2))
    if len(seen)>5: break
