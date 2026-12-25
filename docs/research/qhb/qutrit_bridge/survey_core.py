"""Core certificate quantity in the bridge (A = 0, Zhang-Chen filter h):
L(s) >= L(1) Lam(s), Lam = prod_{sigma<s} fac6(sigma), fac6 = 1 - (c+1)2t/(2cn-(2c+6)s+6)  (Lemma 3, beta=3);
need V * P(s) <= h(s) (L(1) Lam(s))^2, P(s) = sum_{a_d>0} a_d B(s+d)  (crude, drops negative terms).
Reports max over s in [5, s_end] of V P(s) / (h(s) L1^2 Lam^2)."""
import sys
from fractions import Fraction as Fr
from math import comb
from gop_lib import coeffs
from corelarge import B, Lcol
c=8
t,n,s_end=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
V=Lcol(n,t,0); L1=Lcol(n,t,1); h=lambda i:(n-i)*(9*i+n+7*t-1)
fac=lambda s: 1-Fr((c+1)*2*t, 2*c*n-(2*c+6)*s+6)
Bc={}
def Bq(s):
    if s not in Bc: Bc[s]=B(t,n,s) if 0<=s<=2*t else 0
    return Bc[s]
lam=Fr(1); worst=(0,0); rows=[]
for s in range(1,s_end+1):
    if s>1: lam*=fac(s-1)
    if s<5: continue
    a=coeffs(n,t,s)
    P=sum(cf*Bq(s+d) for d,cf in a.items() if cf>0)
    val=Fr(V*P,1)/(h(s)*L1*L1*lam*lam)
    v=float(val)
    if v>worst[0]: worst=(v,s)
    if s in (5,6,8,10,int(0.5*t),t,int(1.5*t),int(1.7*t),int(1.8*t),s_end): rows.append("s=%d:%.3g"%(s,v))
print("t",t,"n",n,"core cert (chain L) max over 5..%d = %.4f at s=%d |"%(s_end,*worst)," ".join(rows),flush=True)
