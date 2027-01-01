import sys
src=open('planar.py').read().split("kk=plane_kernel(0)")[0]
exec(src)
# plane x=0; a=ybar (shift y by -1), b=zbar (shift z by -1). h = 1 + a + b + ab + a^2 + b^2
H=[(0,0),(-1,0),(0,-1),(-1,-1),(-2,0),(0,-2)]
def hpow(n):
    cur={(0,0):1}
    for _ in range(n):
        nxt={}
        for (u,v) in cur:
            for (du,dv) in H:
                k=((u+du)%L,(v+dv)%L); nxt[k]=nxt.get(k,0)^1
        cur={k:1 for k,c in nxt.items() if c}
    return set(cur)
e2=hpow(L-1)
# e1 = (a+b) e2
e1={}
for (u,v) in e2:
    for (du,dv) in [(-1,0),(0,-1)]:
        k=((u+du)%L,(v+dv)%L); e1[k]=e1.get(k,0)^1
e1={k for k,c in e1.items() if c}
def planar(dy,dz,x0=0):
    op=0
    for (u,v) in e2: op^=1<<qidx(1,x0,u+dy,v+dz)
    for (u,v) in e1: op^=1<<qidx(0,x0,u+dy,v+dz)
    return op
p0=planar(0,0)
print("L",L,"planar h^(L-1): weight",popc(p0),"syndrome zero",syn(p0)==0)
kk=plane_kernel(0)
b={}
for s in stabs: add(b,s)
r0=len(b)
for dy in range(L):
  for dz in range(L): add(b,planar(dy,dz))
r1=len(b)
for v in kk: add(b,v)
print("stab",r0,"+ h-translates in plane",r1,"+ full plane kernel",len(b))
print("greedy path cost",path_cost(p0,tries=6))
