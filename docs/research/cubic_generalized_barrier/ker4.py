import sys,random
src=open('ker3.py').read().split("def plane(a,axis,c):")[0]
exec(src)
# kernel vectors outside span b; reduce weight greedily
def popc(v): return bin(v).count('1')
others=[]
bb=dict(b)
for v in KER.values():
    r=reduce(bb,v)
    if r: others.append(v); add(bb,v)
print("missing dims",len(others))
# weight reduction: combine with full span generators (stabs + fractal translates + other missing) greedily
gens=list(stabs)
def describe(v):
    pts=[(i%2,(i//2)//(L*L),((i//2)//L)%L,(i//2)%L) for i in range(NQ) if v>>i&1]
    q1=sum(1 for p in pts if p[0]==0); q2=len(pts)-q1
    xs=sorted(set(p[1] for p in pts)); ys=sorted(set(p[2] for p in pts)); zs=sorted(set(p[3] for p in pts))
    return f"weight {len(pts)} (q1 {q1}, q2 {q2}) x-extent {len(xs)} y {len(ys)} z {len(zs)}"
rng=random.Random(0)
for v in others[:6]:
    best=v
    for it in range(3000):
        g=rng.choice(gens)
        c=best^g
        if popc(c)<popc(best): best=c
    print(describe(best))

def shift(v,dx,dy,dz):
    out=0
    for i in range(NQ):
        if v>>i&1:
            a=i%2; s=i//2; x=s//(L*L); y=(s//L)%L; z=s%L
            out|=1<<qidx(a,x+dx,y+dy,z+dz)
    return out
# take one reduced planar element and add all its translates
v=others[0]; best=v
for it in range(3000):
    g=rng.choice(gens); c=best^g
    if popc(c)<popc(best): best=c
print("seed:",describe(best))
bb=dict(b)
for dx in range(L):
  for dy in range(L):
    for dz in range(L):
      add(bb,shift(best,dx,dy,dz))
print("rank after translates of one planar element:",len(bb),"kernel",len(KER))
# planar elements in other orientations: find kernel vectors supported in single y-plane / z-plane
for axis in (1,2):
    qs=[qidx(a,x,y,z) for a in (0,1) for x in range(L) for y in range(L) for z in range(L) if (x,y,z)[axis]==0]
    piv={}; kk={}
    for q in qs:
        sp=qsyn[q]; oc=1<<q
        while sp:
            p_=sp.bit_length()-1
            if p_ in piv: sp^=piv[p_][0]; oc^=piv[p_][1]
            else: break
        if sp: piv[sp.bit_length()-1]=(sp,oc)
        else: add(kk,oc)
    n0=len(bb)
    for v in kk.values():
        for dx in range(L):
          for dy in range(L):
            for dz in range(L):
              if (dx,dy,dz)[axis]==0 or True:
                  add(bb,shift(v,dx,dy,dz)) if (dx,dy,dz)[axis]!=0 or (dx==0 and dy==0 and dz==0) else None
    print("axis",axis,"planar kernel dim",len(kk),"rank now",len(bb))
