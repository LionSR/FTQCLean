import random, math, itertools
# Lemma A by linear algebra over F2, from the definitions
def run(L,trials,seed):
    rng=random.Random(seed); n=2*L*L
    h=lambda x,y:2*((x%L)*L+(y%L)); v=lambda x,y:h(x,y)+1     # h: (x,y)-(x+1,y), v: (x,y)-(x,y+1)
    plaq=[(1<<h(x,y))^(1<<h(x,y+1))^(1<<v(x,y))^(1<<v(x+1,y)) for x in range(L) for y in range(L)]
    z=0
    for i in range(L): z^=(1<<h(i,0))^(1<<v(0,i))
    ends={}
    for x in range(L):
        for y in range(L):
            ends[h(x,y)]=((x,y),((x+1)%L,y),(1,0) if x==L-1 else (0,0)); ends[v(x,y)]=((x,y),(x,(y+1)%L),(0,1) if y==L-1 else (0,0))
    def classes(C): # F2 homology classes of cycles inside the edge set C
        pot={};par={}
        def find(a):
            if par[a]==a: return a,(0,0)
            r,p=find(par[a]); q=pot[a]; return r,(p[0]^q[0],p[1]^q[1])
        out=set()
        for e in C:
            a,b,c=ends[e]
            for u in (a,b):
                if u not in par: par[u]=u;pot[u]=(0,0)
            ra,pa=find(a);rb,pb=find(b); d=(pa[0]^pb[0]^c[0],pa[1]^pb[1]^c[1])
            if ra==rb: out.add(d)
            else: par[ra]=rb;pot[ra]=d
        s={(0,0)}
        for d in out: s|={(a[0]^d[0],a[1]^d[1]) for a in s}
        return s
    hyp=conc=both=0
    for _ in range(trials):
        p=rng.choice([.5,.8,1.2,1.8,2.5])/n*rng.choice([1,2]); g=list(range(n))
        def f(a):
            while g[a]!=a: g[a]=g[g[a]];a=g[a]
            return a
        gens=list(plaq)
        for i in range(n):
            for j in range(i):
                if rng.random()<p: g[f(i)]=f(j); gens.append((1<<i)^(1<<j))
        cl={}
        for i in range(n): cl.setdefault(f(i),[]).append(i)
        H=any({(1,0),(0,1)}<=classes(C) for C in cl.values())
        basis={}
        def red(w):
            while w:
                b=w.bit_length()
                if b not in basis: return w
                w^=basis[b]
            return 0
        for w in gens:
            w=red(w)
            if w: basis[w.bit_length()]=w
        M=red(z)==0
        assert (not H) or M
        hyp+=H; conc+=M
    print("L",L,"trials",trials,"hypothesis of Lemma A",hyp,"z in W+S",conc)
for L in (2,3,4,5): run(L,1500,L)
# 3.5: area of blocks inside the annulus r<=d<2r, over r^2, worst over positions of v and r in [8l,L/4]; l=1, K blocks
rng=random.Random(1); worst=9
for K in (32,64,128):
    for _ in range(60):
        vx,vy=rng.random(),rng.random(); r=rng.uniform(8,K/4)
        c=0
        for i in range(-K//2,K//2):
            for j in range(-K//2,K//2):
                far=max(math.hypot(a-vx,b-vy) for a in (i,i+1) for b in (j,j+1))
                dx=max(i-vx,vx-i-1,0);dy=max(j-vy,vy-j-1,0)
                if math.hypot(dx,dy)>=r and far<2*r: c+=1
        worst=min(worst,c/r**2)
print("min (area of blocks inside A_r)/r^2 =",round(worst,2),"; claimed >= 1")
