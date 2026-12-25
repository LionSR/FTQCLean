import random
def red(a):
    for d in range(7,3,-1):
        if a>>d&1: a^=0x1F<<(d-4)
    return a
def mul(a,b):
    r=0
    for i in range(4):
        if b>>i&1: r^=a<<i
    return red(r)
inv=[0]*16
for a in range(1,16):
    for b in range(1,16):
        if mul(a,b)==1: inv[a]=b
def conj(t): t2=mul(t,t); return mul(t2,t2)
def h(u,v): # u,v: lists x1..x4,z1..z4
    s=0
    for j in range(4):
        s^=mul(u[j],conj(v[4+j]))^mul(u[4+j],conj(v[j]))
    return s
def rank(rows):
    rows=[r[:] for r in rows]; rk=0
    for c in range(len(rows[0])):
        p=next((i for i in range(rk,len(rows)) if rows[i][c]),None)
        if p is None: continue
        rows[rk],rows[p]=rows[p],rows[rk]
        iv=inv[rows[rk][c]]; rows[rk]=[mul(iv,x) for x in rows[rk]]
        for i in range(len(rows)):
            if i!=rk and rows[i][c]:
                f=rows[i][c]; rows[i]=[x^mul(f,y) for x,y in zip(rows[i],rows[rk])]
        rk+=1
    return rk
rnd=random.Random(7)
def rand_maxiso():
    W=[]
    while len(W)<4:
        v=[rnd.randrange(16) for _ in range(8)]
        if any(h(v,w) for w in W) or h(v,v): continue
        if rank(W+[v])==len(W)+1: W.append(v)
    return W
# chart test: for choice T_j, the chart is W' = T^{-1} W must have invertible x-projection.
# T in {id, swap, (x,z)->(x+z, x)}; inverse maps: id; swap; (X,Z)->(Z, X+Z)
def apply_inv(W,ch):
    out=[]
    for v in W:
        w=v[:]
        for j in range(4):
            X,Z=v[j],v[4+j]
            if ch[j]==0: x,z=X,Z
            elif ch[j]==1: x,z=Z,X
            else: x,z=Z,X^Z
            w[j],w[4+j]=x,z
        out.append(w)
    return out
import itertools
fails=0
for t in range(300):
    W=rand_maxiso()
    ok=False
    for ch in itertools.product(range(3),repeat=4):
        W2=apply_inv(W,ch)
        if rank([r[:4] for r in W2])==4: ok=True;break
    if not ok: fails+=1
print('samples 300, uncovered',fails)
