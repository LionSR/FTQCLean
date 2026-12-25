import itertools, math
from mom import expect_prod_sq, rho
for d in [2,3]:
  for m in [6,8,10,12]:
    sites=list(range(m))
    f={frozenset(B):1.0 for B in itertools.combinations(sites,d)}
    for n in [1,2,4,6]:
        E=expect_prod_sq([f]*n,sites); r=rho([f]*n)
        print(d,m,n, round((E**(1/n))/r,4))
