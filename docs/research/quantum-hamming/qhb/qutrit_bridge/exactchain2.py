import sys
from fractions import Fraction as Fr
from exactchain import *
def ell(t,k): return Fr(7*(k-t)**2, k*(2*t-k+1))
for t,n in [(int(a),int(b)) for a,b in zip(sys.argv[1::2],sys.argv[2::2])]:
    sstar=s_F(t,n)-1
    Cs={s:Cexact(t,n,s) for s in range(0,sstar+3)}
    wg=(0,0); we=(0,0); fails=[]
    for s in range(2,sstar+1):
        B=bestB(t,n,s); ub=Fr(2*t,2*c*n-(2*c+B)*s+B); d=9*ub; need=2*d-d*d
        I=Cs[s]-Cs[s+1]; ratio=Fr(Cs[s],I)
        if s>=t+1 and ell(t,s+1)>1:
            gb=ell(t,s+1)/(ell(t,s+1)-1)
            q=gb*need
            if q>wg[0]: wg=(q,s)
            if q>=1: fails.append(s)
        else:
            q=ratio*need
            if q>we[0]: we=(q,s)
    print("t",t,"n",n,"s>=t+1 geom bound: max %.4f at s=%d"%(float(wg[0]),wg[1]),"fails",fails[:5],"| s<=t exact: max %.4f at s=%d"%(float(we[0]),we[1]),flush=True)
