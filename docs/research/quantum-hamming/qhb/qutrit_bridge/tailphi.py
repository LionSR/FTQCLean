import sys
from fractions import Fraction as Fr
from tail import Cexact
from gop_lib import coeffs
t,n=int(sys.argv[1]),int(sys.argv[2]); A=0
Cc={}
def C(s):
    if s not in Cc: Cc[s]=Cexact(t,n,s) if s>=0 else 0
    return Cc[s]
I=lambda s: C(s)-C(s+1)
for x in [float(a) for a in sys.argv[3:]]:
    s=int(round(x*t)); a=dict(coeffs(n,t,s))
    for d in (-2,-1,0,1,2): a.setdefault(d,0)
    k2=sum(a.values()); k1=a[-2]+a[-1]+a[0]+a[1]; k0=a[-2]+a[-1]+a[0]; km1=a[-2]+a[-1]; km2=a[-2]
    tot=k2*C(s+2)+k1*I(s+1)+k0*I(s)+km1*I(s-1)+km2*I(s-2)
    neg=-km2*I(s-2); posp=tot+neg
    # phi: largest uniform underestimate factor on the consecutive ratios rho_{s-1}=I(s-2)/I(s-1), rho_s=I(s-1)/I(s), rho_{s+1}
    def ok(phi):
        r1=Fr(I(s-2),I(s-1))*phi
        r0=Fr(I(s-1),I(s))*phi if I(s) else None
        rp=Fr(I(s),I(s+1))*phi if I(s+1) else None
        val=-(-km2)*r1+km1
        if r0: val+=Fr(k0)/r0
        if r0 and rp: val+=Fr(k1)/(r0*rp)
        val+=Fr(k2*C(s+2),I(s-1))/(phi**3)
        return val<=0
    lo,hi=Fr(0),Fr(1)
    if not ok(Fr(1)): print("s=%d (%.3f t) tail inequality FAILS exactly"%(s,s/t)); continue
    for _ in range(30):
        mid=(lo+hi)/2
        if ok(mid): hi=mid
        else: lo=mid
    print("s=%d (%.3f t) r=%d -total/neg %.3f  ratios I-2/I-1 %.2f I-1/I0 %.2f; ratio lower bounds may lose up to factor %.3f"%(s,s/t,2*t-s,float(-tot/neg),float(Fr(I(s-2),I(s-1))),float(Fr(I(s-1),I(s))) if I(s) else -1,float(hi)),flush=True)
# j=0 kappa-type lower bound accuracy for I(s-1)/I(s): 7(t-r)^2/(s(r+1)), r = 2t-s
if len(sys.argv)>3:
    for x in [float(a) for a in sys.argv[3:]]:
        s=int(round(x*t)); r=2*t-s
        lb=Fr(7*(t-r)**2, s*(r+1)); tr=Fr(I(s-1),I(s))
        lb2=Fr(7*(t-r-1)**2,(s-1)*(r+2)); tr2=Fr(I(s-2),I(s-1))
        print("  s=%d: j=0 bound accuracy I-1/I0 %.3f, I-2/I-1 %.3f"%(s,float(lb/tr),float(lb2/tr2)))
