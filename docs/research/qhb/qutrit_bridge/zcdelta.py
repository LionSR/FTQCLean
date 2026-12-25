from fractions import Fraction as Fr
from exactchain import Cexact, s_F, bestB, c
from zcjacobi import zc_bound
for t,n in [(20,85),(40,170),(100,424),(60,255)]:
    sf=s_F(t,n); Cs={s:Cexact(t,n,s) for s in range(0,sf+2)}
    w=(0,0); wo=(0,0)
    for s in range(2,sf):
        r=2*t-s; kap=Fr(2*(t-1),8*n-25*t+9*r+8)
        ok=(8*n-25*t+9*r+8)**2>=32*(t-1)*(n-t) and kap<1
        Dn=8*(n-1)-Fr(9*(s-1))/(1-kap)
        d=Fr(9*t)/Dn
        zb=zc_bound(t,n,s)
        p=float(zb*(2*d-d*d)) if ok and Dn>9*t else 9
        B=bestB(t,n,s); ub=Fr(2*t,2*c*n-(2*c+B)*s+B); d2=9*ub; p2=float(zb*(2*d2-d2*d2))
        best=min(p,p2)
        if best>w[0]: w=(best,s)
        if p>wo[0]: wo=(p,s)
    print("t",t,"n",n,"ZC D_n only: max %.4f at s=%d; min(ZC, ours) per s: max %.4f at s=%d"%(wo[0],wo[1],w[0],w[1]),flush=True)
