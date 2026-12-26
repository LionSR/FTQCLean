# Step-two test of V B / L^2 at n0 = 6t - 1 with the bound u_s <= t/(18t - 5s - 1) as reported
# from Zhang-Chen (Eq. 8-9); and monotonicity of the ratio in n.  Usage: python3 chain_t.py 3 4 6
# At n0 = 6t-1: test (a) u_s := 1 - L(s+1)/L(s) over 4 is <= t/(18t-5s-1) (ZC's bound, as reported);
# (b) step criteria with the bound: B(s+1)/B(s) <= (1-4ub_s)^2 ; B(s+2)/B(s) <= ((1-4ub_s)(1-4ub_{s+1}))^2.
from math import comb
from fractions import Fraction as Fr
import sys
def tables(t, n):
    L=[sum((-1)**m*comb(s,m)*sum(3**i*comb(n-s,i) for i in range(t-m+1)) for m in range(s+1)) for s in range(2*t+2)]
    B=[sum(comb(n-s,j)*comb(s,r)*2**s*3**j for j in range(t+1) for r in range(s+1) if s+r+2*j<=2*t) for s in range(2*t+2)]
    return L,B
for t in map(int, sys.argv[1:]):
    n=6*t-1; L,B=tables(t,n)
    ub=lambda s: Fr(t,18*t-5*s-1)
    fa=[s for s in range(1,2*t) if Fr(L[s]-L[s+1],4*L[s])>ub(s)]
    f1=[s for s in range(2,2*t) if Fr(B[s+1],B[s])>(1-4*ub(s))**2]
    f2=[s for s in range(2,2*t-1) if Fr(B[s+2],B[s])>((1-4*ub(s))*(1-4*ub(s+1)))**2]
    f2true=[s for s in range(2,2*t-1) if Fr(B[s+2]*L[s]**2,B[s]*L[s+2]**2)>1]
    print(t,"u-bound fails:",fa,"step1 fails:",f1,"step2 fails:",f2,"true step2 fails:",f2true)

print("--- margins of step2 (min over s>=1 of RHS/LHS) and n-monotonicity of ratio")
for t in map(int, sys.argv[1:]):
    n=6*t-1; L,B=tables(t,n)
    ub=lambda s: Fr(t,18*t-5*s-1)
    m=min((((1-4*ub(s))*(1-4*ub(s+1)))**2/Fr(B[s+2],B[s]), s) for s in range(1,2*t-1))
    V=lambda n: sum(3**i*comb(n,i) for i in range(t+1))
    nonmono=[]
    prev=None
    for nn in range(n, n+60):
        Ln,Bn=tables(t,nn); v=V(nn)
        R=[Fr(v*Bn[s],Ln[s]**2) for s in range(1,2*t+1)]
        if prev and any(a>b for a,b in zip(R,prev)): nonmono.append(nn)
        prev=R
    print(t, "step2 min margin %.4f at s=%d" % (float(m[0]), m[1]), "ratio increases in n at:", nonmono[:5])
print("--- step2 margin over s>=2")
for t in map(int, sys.argv[1:]):
    n=6*t-1; L,B=tables(t,n)
    ub=lambda s: Fr(t,18*t-5*s-1)
    m=min((((1-4*ub(s))*(1-4*ub(s+1)))**2/Fr(B[s+2],B[s]), s) for s in range(2,2*t-1))
    print(t, "%.4f at s=%d" % (float(m[0]), m[1]))
