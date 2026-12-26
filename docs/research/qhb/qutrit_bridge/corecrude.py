import sys
from fractions import Fraction as Fr
import bridge, crude_bridge
from gop_lib import coeffs
def run(t,n,svals):
    P=bridge.kraw_table(n)
    Lv=[sum(P[k][i] for k in range(t+1)) for i in range(n+1)]
    V=Lv[0]; h=lambda i:(n-i)*(9*i+n+7*t-1)
    out=[]
    for s in svals:
        a=coeffs(n,t,s)
        pos=sum(c*crude_bridge.B(t,n,s+d) for d,c in a.items() if c>0 and 0<=s+d)
        out.append((s,float(V*pos/(h(s)*Lv[s]**2))))
    return out
for t in map(int,sys.argv[1:]):
    lo=72*t//17+1; hi=(84+373*t-1)//84
    for n in (lo,hi):
        r=run(t,n,[1,2,3,4,6,int(0.3*t),int(0.8*t),int(1.5*t),int(1.8*t)])
        print("t",t,"n",n," ".join("s=%d:%.3f"%x for x in r),flush=True)
