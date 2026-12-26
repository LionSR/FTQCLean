import sys
from fractions import Fraction as Fr
from exactchain import Cexact, s_F, bestB, c
from zcjacobi import zc_bound
for t,n in [(20,85),(40,170),(100,424),(60,255)]:
    sf=s_F(t,n)
    ends=[sf-1, sf-1+max(1,round(0.02*t))]
    Cs={s:Cexact(t,n,s) for s in range(0,ends[-1]+3)}
    prod={}
    for s in range(2,ends[-1]+1):
        B=bestB(t,n,s)
        if B is None: prod[s]=None; continue
        ub=Fr(2*t,2*c*n-(2*c+B)*s+B); d=9*ub
        prod[s]=float(zc_bound(t,n,s)*(2*d-d*d))
    for e in ends:
        vals=[(v,s) for s,v in prod.items() if s<=e and v is not None]
        none=[s for s,v in prod.items() if s<=e and v is None]
        w=max(vals)
        print("t",t,"n",n,"core end",e,"(s_F=%d)"%sf,"worst Lemma4 product %.4f at s=%d"%w,"Lemma3 fails at",none[:3],flush=True)
    # profile near the end
    print("   profile s, product:", [(s,round(prod[s],3) if prod[s] is not None else None) for s in range(max(2,sf-8),ends[-1]+1)])
