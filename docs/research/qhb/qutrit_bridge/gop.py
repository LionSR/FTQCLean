import sys
from fractions import Fraction as Fr
import bridge
Q=9
def coeffs(n,t,s):
    """9^-n Gamma_s = sum_d a_d C_{s+d}, via T u(s) = [((Q-1)(n-s)+s)u(s) - (Q-1)(n-s)u(s+1) - s u(s-1)]/Q."""
    def T(vec):  # vec: dict offset->coef (as function of position s+offset), returns T applied
        out={}
        for d,a in vec.items():
            p=s+d
            for dd,b in ((0,Fr((Q-1)*(n-p)+p,Q)),(1,Fr(-(Q-1)*(n-p),Q)),(-1,Fr(-p,Q))):
                out[d+dd]=out.get(d+dd,0)+a*b
        return out
    e={0:Fr(1)}; T1=T(e); T2=T(T1)
    A=-9; Bc=8*n-7*t+1; Cc=n*(n+7*t-1)
    res={}
    for v,k in ((T2,A),(T1,Bc),(e,Cc)):
        for d,a in v.items(): res[d]=res.get(d,0)+k*a
    return res
t=int(sys.argv[1]); n=int(sys.argv[2])
P=bridge.kraw_table(n)
Lv=[sum(P[k][i] for k in range(t+1)) for i in range(n+1)]
V=Lv[0]; h=lambda i:(n-i)*(9*i+n+7*t-1)
g=[Lv[i]**2 for i in range(n+1)]
Cs=[Fr(sum(g[i]*P[i][s] for i in range(n+1)),9**n) for s in range(n+1)]
f=[h(i)*Lv[i]**2 for i in range(n+1)]
for s in [1,2,3,5,10,int(0.5*t),t,int(1.5*t),int(1.8*t),int(1.9*t),2*t-1,2*t]:
    a=coeffs(n,t,s)
    G=sum(c*(Cs[s+d] if 0<=s+d<=n else 0) for d,c in a.items())
    Gd=Fr(sum(f[i]*P[i][s] for i in range(n+1)),9**n)
    assert G==Gd,(s,G,Gd)
    absb=sum(abs(c)*(Cs[s+d] if 0<=s+d<=n else 0) for d,c in a.items())
    HL=h(s)*Lv[s]**2
    print("s=%d  V*Gamma/(hL^2)=%.4f  V*sum|a|C/(hL^2)=%.4f  coeffs/h(s): %s"%(s,float(V*G/HL),float(V*absb/HL),
        {d:round(float(c/h(s)),3) for d,c in sorted(a.items())}))
