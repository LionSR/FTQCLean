import sys
from fractions import Fraction as Fr
from math import comb
from gop_lib import coeffs
def Cexact(t,n,s):
    if s>2*t: return 0
    r=2*t-s; tot=0
    for j in range(0,r//2+1):
        for e in range(0,r-2*j+1):
            inner=sum(comb(s-e,a) for a in range(t-r+j, t-e-j+1) if 0<=a<=s-e)
            tot+=7**e*8**j*comb(n-s,j)*comb(s,e)*inner
    return tot
def run(t,n,Amult=1):
    h=lambda i:(n-i)*(9*i+n+7*t-1)
    A=Amult*h(1)
    C=lambda s: Cexact(t,n,s) if 0<=s else 0
    I=lambda s: C(s)-C(s+1)
    print("t",t,"n",n)
    for s in list(range(int(1.85*t),2*t+3)):
        a=coeffs(n,t,s); a=dict(a); a[0]=a.get(0,0)+A
        for d in (-2,-1,0,1,2): a.setdefault(d,0)
        total=sum(a[d]*C(s+d) for d in a)
        # coefficients on C_{s+2}, I_{s+1}, I_s, I_{s-1}, I_{s-2}
        k2=sum(a.values()); k1=a[-2]+a[-1]+a[0]+a[1]; k0=a[-2]+a[-1]+a[0]; km1=a[-2]+a[-1]; km2=a[-2]
        hs=h(s)
        Is=[I(s-2),I(s-1),I(s),I(s+1),C(s+2)]
        print("s=%d r=%d total/(hC_s)=%s | coef/h: C+2 %.3f I+1 %.3f I0 %.3f I-1 %.3f I-2 %.4f | I-2/I-1 %.2f I-1/I0 %.2f I0/I+1 %s"%(
            s,2*t-s, ("%.3f"%float(total/(hs*C(s)))) if C(s) else "C=0:"+("%.3e"%float(total)),
            float(k2/hs),float(k1/hs),float(k0/hs),float(km1/hs),float(km2/hs),
            float(Fr(Is[0],Is[1])) if Is[1] else -1, float(Fr(Is[1],Is[2])) if Is[2] else -1,
            ("%.2f"%float(Fr(Is[2],Is[3]))) if Is[3] else "inf"))
if __name__=="__main__":
    run(int(sys.argv[1]),int(sys.argv[2]),Fr(sys.argv[3]) if len(sys.argv)>3 else 1)
    