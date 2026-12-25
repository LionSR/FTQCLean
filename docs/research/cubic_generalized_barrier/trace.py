import sys
src=open('planar.py').read().split("kk=plane_kernel(0)")[0]
exec(src)
from math import comb
# T_c = sum_k [tr(omega^(c+k)) = 1] A^(L-1-k) B^k ; tr(omega^m)=1 iff m%3 != 0
def Tpoly(c):
    return [(L-1-k,k) for k in range(L) if (c+k)%3!=0]
def ab_to_pattern(terms):
    # A=1+a, B=1+b; A^i = sum_s C(i,s) a^s
    P={}
    for (i,j) in terms:
        for s in range(i+1):
            if comb(i,s)%2==0: continue
            for t in range(j+1):
                if comb(j,t)%2: P[(s,t)]=P.get((s,t),0)^1
    return {k for k,v in P.items() if v}
def planar_op(pattern2,dy=0,dz=0):
    # e2 pattern in (a,b) exponents; a = ybar -> y = -s ; b = zbar -> z = -t ; e1 = (a+b) e2
    e1={}
    for (s,t) in pattern2:
        for (ds,dt) in ((1,0),(0,1)):
            k=(s+ds,t+dt); e1[k]=e1.get(k,0)^1
    op=0
    for (s,t) in pattern2: op^=1<<qidx(1,0,dy-s,dz-t)
    for (s,t),v in e1.items():
        if v: op^=1<<qidx(0,0,dy-s,dz-t)
    return op
kk=plane_kernel(0)
b={}
for s in stabs: add(b,s)
r0=len(b)
ops=[]
for c in (0,1):
    pat=ab_to_pattern(Tpoly(c)); op=planar_op(pat)
    print(f"T_{c}: e2 weight {len(pat)}, op weight {popc(op)}, syndrome zero {syn(op)==0}, greedy cost {path_cost(op,tries=6)}")
    ops.append(pat)
for pat in ops:
    for dy in range(L):
        for dz in range(L): add(b,planar_op(pat,dy,dz))
r1=len(b)
for v in kk: add(b,v)
print("stab",r0,"+ translates of T_0,T_1",r1,"+ plane kernel",len(b))
