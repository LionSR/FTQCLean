import sys,random,time
src=open('span6.py').read().split("rng=random.Random(11)")[0]
exec(src)
def popc(v): return bin(v).count('1')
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

rng=random.Random(9)
def restrict(op,pred):
    out=0; v=op
    while v:
        b=v&-v; i=b.bit_length()-1; v^=b
        s=i//2; x=s//(L*L); y=(s//L)%L; z=s%L
        if pred(x,y,z): out|=b
    return out
# full logicals
T0=planar_op(ab_to_pattern(Tpoly(0)))
def fr3(a,n):
    M=F if a==0 else G
    cur={(0,0,0):1}
    for _ in range(n):
        nxt={}
        for (u,v,w_),c in cur.items():
            for m in M:
                k=((u-m[0])%L,(v-m[1])%L,(w_-m[2])%L); nxt[k]=nxt.get(k,0)^1
        cur={k:1 for k,c in nxt.items() if c}
    return list(cur)
F3=0
for (u,v,w_) in fr3(0,L-1): F3^=1<<qidx(0,u,v,w_)
G3=0
for (u,v,w_) in fr3(1,L-1): G3^=1<<qidx(1,u,v,w_)
cases={
 "half planar T0 (y<8)": restrict(T0,lambda x,y,z: y<8),
 "half planar T0 (y+z<12)": restrict(T0,lambda x,y,z: (y+z)<12),
 "half 3D fractal f (z<8)": restrict(F3,lambda x,y,z: z<8),
 "half 3D fractal g (x<8)": restrict(G3,lambda x,y,z: x<8),
 "quarter 3D fractal f (z<8,y<8)": restrict(F3,lambda x,y,z: z<8 and y<8),
 "planar T0 + 3D f, halves": restrict(T0^F3,lambda x,y,z: y<8),
}
for name,op in cases.items():
    t=time.time(); r=test2(op)
    print(f"{name}: {r} ({time.time()-t:.0f}s)",flush=True)
