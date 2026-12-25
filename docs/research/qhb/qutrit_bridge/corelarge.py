import sys
from fractions import Fraction as Fr
from math import comb
from gop_lib import coeffs
c=8
def Lcol(n,t,s):
    Q=9; a,b=1,(Q-1)*n-Q*s; tot=a+b
    for i in range(1,t):
        num=((Q-1)*(n-i)+i-Q*s)*b-(Q-1)*(n-i+1)*a; a,b=b,num//(i+1); tot+=b
    return tot
def B(t,n,s):
    tot=0
    for r in range(s+1):
        for j in range(n-s+1):
            if s+r+2*j>2*t: break
            tot+=comb(n-s,j)*comb(s,r)*(c-1)**r*2**(s-r)*c**j
    return tot
def Cex(t,n,s):
    # exact C_s via patterns: a+b+e=s on support, j off support: b+e+j<=t, a+e+j<=t
    tot=0
    for e in range(s+1):
        for a in range(s-e+1):
            b=s-e-a; m=t-e-max(a,b)
            if m<0: continue
            mult=comb(s,e)*comb(s-e,a)*7**e
            tot+=mult*sum(comb(n-s,j)*8**j for j in range(m+1))
    return tot
if __name__=="__main__":
    t=int(sys.argv[1]); n=int(sys.argv[2]); Amult=Fr(sys.argv[3]) if len(sys.argv)>3 else 0
    V=Lcol(n,t,0); h=lambda i:(n-i)*(9*i+n+7*t-1); A=Amult*h(1)
    out=[]
    for s in range(1,int(sys.argv[4]) if len(sys.argv)>4 else 9):
        a=coeffs(n,t,s); a=dict(a); a[0]=a.get(0,0)+A
        L=Lcol(n,t,s)
        pos=sum(cf*B(t,n,s+d) for d,cf in a.items() if cf>0)
        ex=sum(cf*Cex(t,n,s+d) for d,cf in a.items())
        out.append("s=%d crude+ %.3f exact %.3f"%(s,float(V*pos/((A+h(s))*L*L)),float(V*ex/((A+h(s))*L*L))))
    print("t",t,"n",n,"A/h1",Amult," | ".join(out),flush=True)
    