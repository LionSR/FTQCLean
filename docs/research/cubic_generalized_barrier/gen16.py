import sys,random
src=open('planar.py').read().split("kk=plane_kernel(0)")[0]
exec(src)
def fr(a,n):
    M=F if a==0 else G
    cur={(0,0,0):1}
    for _ in range(n):
        nxt={}
        for (u,v,w_),c in cur.items():
            for m in M:
                k=((u-m[0])%L,(v-m[1])%L,(w_-m[2])%L); nxt[k]=nxt.get(k,0)^1
        cur={k:1 for k,c in nxt.items() if c}
    return list(cur)
def op_of(a,offs,dx=0,dy=0,dz=0):
    v=0
    for (u,w1,w2) in offs: v^=1<<qidx(a,dx+u,dy+w1,dz+w2)
    return v
def shift(v,dx,dy,dz):
    out=0; i=0; vv=v
    while vv:
        b=vv&-vv; i=b.bit_length()-1; vv^=b
        a=i%2; s=i//2; x=s//(L*L); y=(s//L)%L; z=s%L
        out|=1<<qidx(a,x+dx,y+dy,z+dz)
    return out
b={}
for s in stabs: add(b,s)
fams=[]
for a in (0,1):
    offs=fr(a,L-1); v0=op_of(a,offs); fams.append(v0)
    for x in range(L):
      for y in range(L):
        for z in range(L): add(b,op_of(a,offs,x,y,z))
print("stabs+3D fractals",len(b))
for axis in (0,1,2):
    kk=plane_kernel(axis)
    rng=random.Random(1); vecs=list(kk)
    for it in range(20000):
        i=rng.randrange(len(vecs)); j=rng.randrange(len(vecs))
        if i!=j and popc(vecs[i]^vecs[j])<popc(vecs[i]): vecs[i]^=vecs[j]
    seed=min(vecs,key=popc)
    for x in range(L):
      for y in range(L):
        for z in range(L): add(b,shift(seed,x,y,z))
    print("after planar seed axis",axis,"weight",popc(seed),"rank",len(b),"kernel",len(KER),flush=True)
for a,v0 in enumerate(fams):
    print("3D fractal qubit",a+1,"weight",popc(v0),"greedy path cost",path_cost(v0,tries=5),flush=True)

miss=[v for v in KER.values() if reduce(b,v)]
print("missing count",len(miss))
v=reduce(b,miss[0])
gens=list(stabs)
rng=random.Random(3)
best=v
for it in range(20000):
    g=rng.choice(gens); c=best^g
    if popc(c)<=popc(best): best=c
pts=[(i%2,(i//2)//(L*L),((i//2)//L)%L,(i//2)%L) for i in range(NQ) if best>>i&1]
print("missing rep weight",len(pts),"q1",sum(p[0]==0 for p in pts),"extents",len(set(p[1] for p in pts)),len(set(p[2] for p in pts)),len(set(p[3] for p in pts)))
# test: is it a product of whole planes or lines? try candidates: all-ones lines/planes on each qubit type
cands=[]
for a in (0,1):
  for axis in range(3):
    for c in range(L):
      v=0
      for x in range(L):
        for y in range(L):
          for z in range(L):
            if (x,y,z)[axis]==c: v|=1<<qidx(a,x,y,z)
      cands.append(('plane',a,axis,c,v))
  for (ax1,ax2) in ((0,1),(0,2),(1,2)):
    for c1 in range(L):
      for c2 in range(L):
        v=0
        for t in range(L):
          p=[0,0,0]; p[ax1]=c1; p[ax2]=c2; p[3-ax1-ax2]=t
          v|=1<<qidx(a,*p)
        cands.append(('line',a,(ax1,ax2),(c1,c2),v))
bb=dict(b); found=[]
for c in cands:
    if syn(c[-1])==0 and add(bb,c[-1]): found.append(c[:4])
print("zero-syndrome planes/lines adding rank:",found[:5],"rank",len(bb))
print("missing rep greedy path cost",path_cost(best,tries=10))
