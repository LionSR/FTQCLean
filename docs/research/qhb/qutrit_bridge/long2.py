import sys; sys.argv=['x','none']
exec(open('qudit_q34.py').read().replace('if __name__ == "__main__":','if False:').replace('if __name__ == "__main__" and','if False and'))
from fractions import Fraction as Fr
c=8; beta=Fr(25,8)
for t in [10,20,40,60]:
    n=-(-(373*t+84)//84); w=(9,0)
    for s in range(2,2*t):
        th=frac_theta(c,n,t,s); kap=Fr(c*(2*n-2*t-s-1),2*t-s); rh=rho(c,t,n,s,beta)
        m=float(rh-((c+1)*(1-rh)*(1+th)/(kap-1)+(2-rh)*th))
        w=min(w,(m,s))
    print("t",t,"n",n,"min (*) margin over s>=2: %.4f at s=%d"%w,flush=True)
