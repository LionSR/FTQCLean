import sys,random
src=open('adv.py').read().split("cases={")[0]
exec(src)
def rel_cost(v,S,tries=8,seed=0):
    rng=random.Random(seed); outside=((1<<L**3)-1)&~S
    qs=[i for i in range(NQ) if v>>i&1]
    best=10**9
    for t in range(tries):
        rem=set(qs); s=0; mx=0; q=rng.choice(qs)
        while True:
            rem.discard(q); s^=qsyn[q]; mx=max(mx,popc(s&outside))
            if not rem or mx>=best: break
            sc=[(popc((s^qsyn[c])&outside),c) for c in rem]
            m0=min(sc)[0]; q=rng.choice([c for k,c in sc if k==m0])
        if not rem: best=min(best,mx)
    return best
for name,op in [("half T0 y<L/2",restrict(T0,lambda x,y,z: y<L//2)),("full T0",T0),("half f3 z<L/2",restrict(F3,lambda x,y,z:z<L//2))]:
    S=syn(op)
    print(f"L={L} {name}: |S|={popc(S)} weight={popc(op)} greedy relative cost={rel_cost(op,S)}",flush=True)
