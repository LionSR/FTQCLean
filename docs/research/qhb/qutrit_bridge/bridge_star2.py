import sys; sys.argv=['x','none']
exec(open('qudit_q34.py').read().replace('if __name__ == "__main__":','if False:').replace('if __name__ == "__main__" and','if False and'))
from fractions import Fraction as Fr
import sys as _s
_s.path.insert(0,'/tmp/claude-0/s/031636734556/scratchpad/q3')
from survey_tail import s_F
c=8
def HB(B,a,b,k): return 2*c*a-B*b-2*c*k+2*c
def bestB(t,n,s):
    a,b=n-1-s,s-1
    for B in range(2,12):
        if HB(B,a,b,t)>0 and (B-2)*HB(B,a,b,t-1)>=2*(t-1)*(2*c+B): return B
    return None
for t,n in [(20,85),(40,170),(100,424)]:
    sstar=s_F(t,n)-1; worst=(9,0)
    for s in range(2,sstar):
        B=bestB(t,n,s)
        if B is None: print("no B at",s); break
        beta=Fr(B,2)
        th=frac_theta(c,n,t,s); kap=Fr(c*(2*n-2*t-s-1),2*t-s); rh=rho(c,t,n,s,beta)
        m=float(rh-((c+1)*(1-rh)*(1+th)/(kap-1)+(2-rh)*th))
        worst=min(worst,(m,s,B))
    print("t",t,"n",n,"per-s best B: min (*) margin %.4f at s=%d (B=%d)"%worst,flush=True)
def th_uniform(s,mu):
    def R1(r): return Fr((s-r)*(c-1),2*(r+1))
    def R2(r): return Fr(2*r*c,(c-1)*(s-r+1))*mu if r>=1 else Fr(0)
    L=[1/(R1(r)+R2(r)) for r in range(s)]+[Fr(0),Fr(0)]
    return max((L[k-1] if k>=1 else 0)+L[k+1] for k in range(s+1))
print("--- uniform mu (Lean-feasible) ---")
for t,n in [(20,85),(40,170),(100,424)]:
    sstar=s_F(t,n)-1; worst=(9,0)
    for s in range(2,sstar):
        B=bestB(t,n,s); beta=Fr(B,2)
        mu=Fr(2*n-2*t-s-1,2*t-s+1)
        th=th_uniform(s,mu); kap=Fr(c*(2*n-2*t-s-1),2*t-s); rh=rho(c,t,n,s,beta)
        m=float(rh-((c+1)*(1-rh)*(1+th)/(kap-1)+(2-rh)*th))
        worst=min(worst,(m,s,B))
    print("t",t,"n",n,"uniform-mu min (*) margin %.4f at s=%d (B=%d)"%worst,flush=True)
