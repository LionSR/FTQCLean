import random, math, sys, copy
from mom import expect_prod_sq, rho
random.seed(int(sys.argv[1])); d=int(sys.argv[2]); n=int(sys.argv[3]); m=int(sys.argv[4])
sites=list(range(m))
def rnd():
    return {frozenset(random.sample(sites,d)):random.random() for _ in range(random.randint(1,4))}
def score(F):
    r=rho(F); return (expect_prod_sq(F,sites)**(1/n))/r if r>0 else 0
F=[rnd() for _ in range(n)]; best=score(F)
for it in range(int(sys.argv[5])):
    G=copy.deepcopy(F); i=random.randrange(n); op=random.random()
    if op<0.4: G[i][frozenset(random.sample(sites,d))]=random.random()
    elif op<0.7 and len(G[i])>1: del G[i][random.choice(list(G[i]))]
    elif op<0.85:
        B=random.choice(list(G[i])); G[i][B]*=random.uniform(0.5,2)
    else: G[i]=copy.deepcopy(G[random.randrange(n)])
    s=score(G)
    if s>=best: best,F=s,G
print(d,n,m,round(best,4)); print(F)
