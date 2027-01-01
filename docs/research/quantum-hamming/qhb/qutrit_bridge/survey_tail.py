"""Tail survey with provable ratio bounds only.
R_k = I_{k-1}/I_k >= l_k = 7 (t-r_k)^2 / (k (r_k+1)), r_k = 2t-k  (termwise j -> j).
Tail inequality at s (s <= 2t): k2 C_{s+2} + k1 I_{s+1} + k0 I_s + km1 I_{s-1} + km2 I_{s-2} <= 0, km2<0.
Divide by I_{s-1}: need |km2| R_{s-1} >= km1 + k0/R_s + k1/(R_s R_{s+1}) + k2 C_{s+2}/I_{s-1},
C_{s+2}/I_{s-1} <= (1/(R_s R_{s+1})) * g, g = sum_{m>=1} prod 1/R <= (1/l_{s+2})/(1-1/l_{s+2}).
Since all k's except km2 are >= 0 (checked), lower bounds on R suffice."""
import sys
from fractions import Fraction as Fr
from gop_lib import coeffs
c=8
def lk(t,k):
    r=2*t-k
    if r<0: return None
    return Fr(7*(t-r)**2, k*(r+1))
def F(t,n,s):
    a=dict(coeffs(n,t,s))
    for d in (-2,-1,0,1,2): a.setdefault(d,0)
    k2=sum(a.values()); k1=a[-2]+a[-1]+a[0]+a[1]; k0=a[-2]+a[-1]+a[0]; km1=a[-2]+a[-1]; km2=a[-2]
    if s>2*t:
        # s=2t+1: Gamma = a_{-1} C_{2t} + a_{-2} C_{2t-1}; s=2t+2: a_{-2} C_{2t}
        if s==2*t+1:
            R=1+lk(t,2*t)  # C_{2t-1}/C_{2t} >= 1 + l_{2t}
            return -a[-2]*R - a[-1]
        return -a[-2]
    if km2>=0 or min(k2,k1,k0,km1)<0: return None  # structure assumption fails
    Rm1=lk(t,s-1); R0=lk(t,s); Rp=lk(t,s+1) if s+1<=2*t else None
    val=-km2*Rm1-km1
    val-=Fr(k0)/R0
    if Rp is not None:
        val-=Fr(k1)/(R0*Rp)
        if s+2<=2*t:
            l2=lk(t,s+2); g=(1/l2)/(1-1/l2) if l2>1 else None
            if g is None: return None
            val-=k2*g/(R0*Rp)
    return val
def s_F(t,n):
    # smallest s such that F>=0 for all s'..2t+2 ; scan downward from 2t+2
    s=2*t+2
    while s>=int(1.6*t):
        v=F(t,n,s)
        if v is None or v<0: return s+1
        s-=1
    return s+1
def HB(B,cc,a,b,k): return 2*cc*a-B*b-2*cc*k+2*cc
def s_L3(t,n):
    best=0
    for B in (5,6,7,8):
        s=min(2*t,n-2)
        while s>=1:
            a,b=n-1-s,s-1
            if HB(B,c,a,b,t)>0 and (B-2)*HB(B,c,a,b,t-1)>=2*(t-1)*(2*c+B): break
            s-=1
        best=max(best,s)
    return best
if __name__=="__main__":
    ts=[int(x) for x in sys.argv[1:]]
    for t in ts:
        lo=72*t//17+1; hi=(84+373*t-1)//84
        for n in sorted({lo,(lo+hi)//2,hi}):
            sf=s_F(t,n); sl=s_L3(t,n)
            print("t %d n %d nu %.3f  s_F %d (%.4f t)  s_L3 %d (%.4f t)  gap %+.4f t %s"%(t,n,n/t,sf,sf/t,sl,sl/t,(sl-sf)/t,"OK" if sf<=sl else "GAP<0"),flush=True)
