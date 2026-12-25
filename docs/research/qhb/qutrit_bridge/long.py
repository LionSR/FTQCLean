import sys; sys.argv=['x','none']
exec(open('qudit_q34.py').read().replace('if __name__ == "__main__":','if False:').replace('if __name__ == "__main__" and','if False and'))
from fractions import Fraction as Fr
c=8; beta=Fr(25,8)
for t in [2,5,10,20,30,40]:
    n=-(-(373*t+84)//84)
    l3=[]; S=[]; st=[]
    for s in range(1,2*t+1):
        a,b=n-1-s,s-1
        Ps=[P(c,a,b,k) for k in range(t+1)]; l=Ps[t]+c*Ps[t-1]
        if min(Ps)<=0 or l<=0 or Fr(Ps[t-1],l)>ubar(c,t,n,s,beta) or (c+1)*ubar(c,t,n,s,beta)>=1: l3.append(s)
        if s<2*t:
            r=Fr(B(c,t,n,s+1),B(c,t,n,s))/rho(c,t,n,s,beta)
            if r>1: S.append((s,round(float(r),3)))
            th=frac_theta(c,n,t,s); kap=Fr(c*(2*n-2*t-s-1),2*t-s); rh=rho(c,t,n,s,beta)
            if rh < (c+1)*(1-rh)*(1+th)/(kap-1)+(2-rh)*th: st.append(s)
    E1=Fr(V(c,t,n)*B(c,t,n,1),L(c,t,n,1)**2)
    print("t",t,"n",n,"Lemma3 fails",l3[:5],"(S) fails",S[:4],"(*)frac fails",st[:6],"E(1)=%.3f"%float(E1),flush=True)
