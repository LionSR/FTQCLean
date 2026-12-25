import sys,random
src=open('span2.py').read().split("rng=random.Random(1)")[0]
exec(src)
def popc(v): return bin(v).count('1')
def plane_kernel(axis):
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
    return list(kk.values())
def path_cost(v,tries=20,seed=0):
    rng=random.Random(seed)
    qs=[i for i in range(NQ) if v>>i&1]
    best=10**9
    for t in range(tries):
        rem=set(qs); s=0; mx=0
        start=rng.choice(qs)
        q=start
        while True:
            rem.discard(q); s^=qsyn[q]; mx=max(mx,popc(s))
            if not rem: break
            if mx>=best: break
            cand=sorted(rem,key=lambda q:popc(s^qsyn[q]))
            m0=popc(s^qsyn[cand[0]])
            ties=[c for c in cand if popc(s^qsyn[c])==m0]
            q=rng.choice(ties)
        if not rem: best=min(best,mx)
    return best
kk=plane_kernel(0)
print("L",L,"x-plane kernel dim",len(kk))
# reduce weights within plane kernel
rng=random.Random(1)
vecs=list(kk)
for it in range(20000):
    i=rng.randrange(len(vecs)); j=rng.randrange(len(vecs))
    if i!=j and popc(vecs[i]^vecs[j])<popc(vecs[i]): vecs[i]^=vecs[j]
vecs.sort(key=popc)
print("min weights",[popc(v) for v in vecs[:8]])
for v in vecs[:4]:
    print("weight",popc(v),"greedy path cost (excitations)",path_cost(v))
