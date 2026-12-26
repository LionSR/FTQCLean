import sys,random
src=open('adv3.py').read().split("for name,op in")[0]
exec(src)
rng=random.Random(4)
for dens in [0.01,0.03,0.1]:
    res=[]
    for tr in range(3):
        op=0
        for q in range(NQ):
            if rng.random()<dens: op|=1<<q
        S=syn(op); res.append(rel_cost(op,S,tries=3,seed=tr))
    print(f"L={L} density {dens}: greedy relative costs {res}",flush=True)
