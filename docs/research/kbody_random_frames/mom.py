# exact E prod_i h_i^2 for small chaos families, compare with rho_d^n
import itertools, math, random, sys
def expect_prod_sq(fields, sites):
    # fields: list of dict frozenset->coef ; exact average over all sign vectors
    tot=0.0; m=len(sites); idx={s:i for i,s in enumerate(sites)}
    for bits in range(1<<m):
        z=[1 if (bits>>i)&1 else -1 for i in range(m)]
        p=1.0
        for f in fields:
            h=sum(c*math.prod(z[idx[x]] for x in B) for B,c in f.items())
            p*=h*h
        tot+=p
    return tot/(1<<m)
def rho(fields):
    best=0
    for f in fields:
        s=0
        for g in fields:
            s+=sum(abs(c)*abs(c2) for B,c in f.items() for B2,c2 in g.items() if B & B2)
        best=max(best,s)
    return best
if __name__=="__main__":
  random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
  worst=0
  for trial in range(400):
      m=random.randint(4,12); d=random.choice([2,3]); n=random.randint(1,6)
      sites=list(range(m))
      fields=[]
      for i in range(n):
          f={}
          for _ in range(random.randint(1,6)):
              B=frozenset(random.sample(sites,d)); f[B]=random.uniform(0,1)
          fields.append(f)
      E=expect_prod_sq(fields,sites); r=rho(fields)
      ratio=(E**(1/n))/r if r>0 else 0
      if ratio>worst: worst=ratio; print(f"d={d} n={n} m={m} E^(1/n)/rho={ratio:.3f}")
  print("worst",worst)
  