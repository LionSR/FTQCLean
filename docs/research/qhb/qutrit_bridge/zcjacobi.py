import sys
from fractions import Fraction as Fr
from exactchain import Cexact, s_F, bestB, c
def zc_bound(t,n,s):
    N=n-s-1; r=2*t-s
    q=Fr(r,8*(2*n-4*t+r))
    A=(1+8*q)*(1+q)/(1-q)**2; Bq=2*(1+8*q)/(1-q)**2
    def z(e):
        if e==0: return Fr(2,7*(s+1)) if s%2==1 else Fr(0)
        if e<1 or e>min(s,r-1) or (e%2)==(s%2): return Fr(0)
        m=s-e; rho=Fr(r-e-1,2)
        return Fr(14*(e+1)*(m+1))*(rho+1)/(32*e*(e+1)*(N-rho)+49*(m+1)**2*(rho+1))
    nodes=[cc for cc in range(0,min(s,r)+1) if cc%2==s%2]
    mz=max((z(cc-1) if cc>=1 else Fr(0))+z(cc+1) for cc in nodes) if nodes else Fr(0)
    return A+Bq*mz
for t,n in [(int(a),int(b)) for a,b in zip(sys.argv[1::2],sys.argv[2::2])]:
    sstar=s_F(t,n)-1
    Cs={s:Cexact(t,n,s) for s in range(0,sstar+3)}
    w=(0,0); acc=(9,0); fails=[]
    for s in range(2,sstar+1):
        B=bestB(t,n,s); ub=Fr(2*t,2*c*n-(2*c+B)*s+B); d=9*ub; need=2*d-d*d
        I=Cs[s]-Cs[s+1]; ex=Fr(Cs[s],I); zb=zc_bound(t,n,s)
        if zb<ex: print("BOUND INVALID at",s); break
        q=zb*need
        if q>w[0]: w=(q,s)
        if q>=1: fails.append(s)
        acc=min(acc,(ex/zb,s))
    print("t",t,"n",n,"ZC node bound x (2d-d^2): max %.4f at s=%d; fails %s; worst accuracy ex/bound %.3f at s=%d"%(float(w[0]),w[1],fails[:5],float(acc[0]),acc[1]),flush=True)
