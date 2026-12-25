import sys; sys.argv=['x','none']
exec(open('qudit_q34.py').read().replace('if __name__ == "__main__":','if False:').replace('if __name__ == "__main__" and','if False and'))
from fractions import Fraction as Fr
from math import sqrt, ceil
c = 8
for beta in [Fr(3),Fr(4)]:
  for t in [2,5,10,15,20,25,30]:
    n=(9*t+1)//2  # = ceil(4.5t)
    l3=[];S=[];st=[];cr=0
    for s in range(1,2*t+1):
        a,b=n-1-s,s-1
        Ps=[P(c,a,b,k) for k in range(t+1)]; l=Ps[t]+c*Ps[t-1]
        if min(Ps)<=0 or l<=0 or Fr(Ps[t-1],l)>ubar(c,t,n,s,beta) or (c+1)*ubar(c,t,n,s,beta)>=1: l3.append(s)
        cr=max(cr,float(Fr(V(c,t,n)*B(c,t,n,s),l*l)) if l>0 else 99)
        if s<2*t:
            if Fr(B(c,t,n,s+1),B(c,t,n,s))>rho(c,t,n,s,beta): S.append(s)
            th=frac_theta(c,n,t,s); kap=Fr(c*(2*n-2*t-s-1),2*t-s); rh=rho(c,t,n,s,beta)
            if rh < (c+1)*(1-rh)*(1+th)/(kap-1)+(2-rh)*th: st.append(s)
    print("beta",beta,"t",t,"n",n,"crude max %.3f"%cr,"Lemma3 fails",l3[:4],"(S) fails",S[:4],"(*)frac fails",st[:4],flush=True)
import sys; sys.argv=['x','none']
exec(open('qudit_q34.py').read().replace('if __name__ == "__main__":','if False:').replace('if __name__ == "__main__" and','if False and'))
from fractions import Fraction as Fr
c=8; beta=Fr(3)
for t in [2,5,10,20,40,80]:
  for n in [(9*t+1)//2, 4*t+1]:
    E1=Fr(V(c,t,n)*B(c,t,n,1),L(c,t,n,1)**2)
    r=Fr(B(c,t,n,2),B(c,t,n,1))/rho(c,t,n,1,beta)
    print("t",t,"n",n,"E(1)=%.4f  B(2)/(rho_1 B(1))=%.4f  product %.4f"%(float(E1),float(r),float(E1*r)),flush=True)
