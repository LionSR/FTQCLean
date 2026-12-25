import random, sys
def run(L, p1, p2, trials, rng):
    # edges: h(x,y): x->x+1 ; v(x,y): y->y+1
    H=lambda x,y: (x%L)*L+(y%L); V=lambda x,y: L*L+(x%L)*L+(y%L)
    n=2*L*L
    def bd(e):
        if e<L*L: x,y=divmod(e,L); return [(x,y),((x+1)%L,y)]
        e-=L*L; x,y=divmod(e,L); return [(x,y),(x,(y+1)%L)]
    vid=lambda v: v[0]*L+v[1]
    bmask=[0]*n
    for e in range(n):
        for v in bd(e): bmask[e]^=1<<vid(v)
    wx=lambda w: bin(sum(((w>>H(0,y))&1)<<0 for y in range(L))).count('1')
    hits=0
    for _ in range(trials):
        gens=[]
        for e in range(n):
            if rng.random()<2*p1: gens.append(1<<e)
        for x in range(0,L,2):
            for y in range(L):
                if rng.random()<2*p2: gens.append((1<<H(x,y))|(1<<H(x+1,y)))
                if rng.random()<2*p2: gens.append((1<<V(y,x))|(1<<V(y,x+1)))
        # pairs (boundary, vector); eliminate on boundary to get cycles in W
        piv={}; cycles=[]
        for g in gens:
            b=0; w=g; m=g
            while m:
                lb=m&-m; e=lb.bit_length()-1; b^=bmask[e]; m^=lb
            while b:
                t=b.bit_length()-1
                if t in piv:
                    pb,pw=piv[t]; b^=pb; w^=pw
                else:
                    piv[t]=(b,w); break
            if not b: cycles.append(w)
        def wind(w):
            a=sum((w>>H(0,y))&1 for y in range(L))%2
            c=sum((w>>V(x,0))&1 for x in range(L))%2
            return a or c
        if any(wind(w) for w in cycles): hits+=1
    return hits/trials
rng=random.Random(1)
for L in [12,24]:
  for p in [0.25,0.23,0.21]:
    row=[]
    for f in [0.0,0.5,1.0]:  # fraction of "noise" in dimer part via x
        # (1-2p)=(1-2p1)(1-2p2); p2 share: choose 1-2p2=(1-2p)**f
        y=(1-2*p)**f; x=(1-2*p)/y; p1=(1-x)/2; p2=(1-y)/2
        row.append((f,round(run(L,p1,p2,200 if L==12 else 80,rng),3)))
    print(L,p,row,flush=True)
