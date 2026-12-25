from math import comb, factorial as fa
from fractions import Fraction as Fr
def kraw(n,j,i): return sum((-1)**s*3**(j-s)*comb(i,s)*comb(n-i,j-s) for s in range(j+1))   # Lean krawtchouk 3 n j i
def weights(n,r,wB,wS):  # StabCode.shadowLPWeight, exactly
    return [sum(wB[j]*(kraw(n,j,i)-(2**r if i==j else 0)) - wS[j]*((-1)**i*kraw(n,j,i)) for j in range(n+1)) for i in range(n+1)]
def cert(t):  # Lemma D closed forms, scaled by 2^r (positive scaling keeps L1-L4)
    n=6*t+3; X=lambda m: 2**(2*t)*fa(3*t+1-m)//fa(t-m)
    wB=[X(j//2) if j//2<=t else 0 for j in range(n+1)]
    wS=[2*X(j//2) if (j%2==0 and j//2<=t) else 0 for j in range(n+1)]
    return n,wB,wS,X
ok_all=True
for t in range(0,41):
    n,wB,wS,X=cert(t); r=n-1; d=2*t+2
    # library weight with wB,wS scaled by 2^r: w_lib = 2^r * w  ; compute with rationals
    wBr=[Fr(x,2**r) for x in wB]; wSr=[Fr(x,2**r) for x in wS]
    w=weights(n,r,wBr,wSr)
    L=all(wBr[j]<=0 for j in range(d,n+1)) and all(x>=0 for x in wSr) and w[0]>0 and all(x>=0 for x in w[1:])
    vals=all(w[i]==(X(i//2) if i<d else 0) for i in range(n+1))
    ok_all&= L and vals
    if t<=6 or t%10==0: print(t,"L1-L4",L,"w closed form",vals)
print("ALL t<=40:",ok_all)
# padding lift to every shorter length, t<=5
def lift(m,wB,wS):
    LB=[2**m*sum(comb(m,k)*(wB[l+k] if l+k<len(wB) else 0) for k in range(m+1)) for l in range(len(wB)-m)]
    LS=[4**m*wS[l+m] for l in range(len(wS)-m)]
    return LB,LS
okl=True
for t in range(0,6):
    n,wB,wS,X=cert(t); d=2*t+2
    wBr=[Fr(x,2**(n-1)) for x in wB]; wSr=[Fr(x,2**(n-1)) for x in wS]
    for m in range(1,n):
        nn=n-m; LB,LS=lift(m,wBr,wSr); w=weights(nn,nn-1,LB,LS)
        good=all(LB[j]<=0 for j in range(d,nn+1)) and all(x>=0 for x in LS) and w[0]>0 and all(x>=0 for x in w[1:])
        okl&=good
        if not good: print("lift fail",t,nn)
print("padding lift ok for all shorter n, t<=5:",okl)
