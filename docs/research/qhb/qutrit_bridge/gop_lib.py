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
