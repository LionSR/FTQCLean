import sys; sys.argv=['x','none']
exec(open('qudit_q34.py').read().replace('if __name__ == "__main__":','if False:').replace('if __name__ == "__main__" and','if False and'))
from fractions import Fraction as Fr
import sys as _s
_s.path.insert(0,'/tmp/claude-0/s/031636734556/scratchpad/q3')
from survey_tail import s_F
c=8; beta=Fr(3)
for t in [10,20,40,60,100]:
    lo=72*t//17+1; hi=(84+373*t-1)//84
    for n in sorted({lo,hi}):
        sstar=s_F(t,n)-1
        worst=(9,0); Sfail=[]
        for s in range(1,sstar):
            r=float(Fr(B(c,t,n,s+1),B(c,t,n,s))/rho(c,t,n,s,beta))
            if r>1: Sfail.append((s,round(r,3)))
            if s>=2:
                th=frac_theta(c,n,t,s); kap=Fr(c*(2*n-2*t-s-1),2*t-s); rh=rho(c,t,n,s,beta)
                m=float(rh-((c+1)*(1-rh)*(1+th)/(kap-1)+(2-rh)*th))
                worst=min(worst,(m,s))
        E1=float(Fr(V(c,t,n)*B(c,t,n,1),L(c,t,n,1)**2))
        print("t",t,"n",n,"s*",sstar,"(S) fails",Sfail[:4],"(*)frac min margin s>=2: %.4f at s=%d"%worst,"E(1)=%.3f"%E1,flush=True)
