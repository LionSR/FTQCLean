import sys
from fractions import Fraction as Fr
import bridge, crude_bridge
from gop_lib import coeffs
t=int(sys.argv[1]); n=int(sys.argv[2]); mult=Fr(sys.argv[3])
P=bridge.kraw_table(n)
Lv=[sum(P[k][i] for k in range(t+1)) for i in range(n+1)]
V=Lv[0]; h=lambda i:(n-i)*(9*i+n+7*t-1)
A=mult*h(1)
g=[Lv[i]**2 for i in range(n+1)]
C=[Fr(sum(g[i]*P[i][s] for i in range(n+1)),9**n) for s in range(n+1)]
# exact blended condition and crude core bound
bad=[]; tailstart=None; core=[]
for s in range(1,2*t+1):
    a=coeffs(n,t,s)
    G=sum(c*(C[s+d] if 0<=s+d<=n else 0) for d,c in a.items())
    lhs=V*(A*C[s]+G); rhs=(A+h(s))*Lv[s]**2
    if lhs>rhs: bad.append(s)
    if tailstart is None and A*C[s]+G<=0: tailstart=s
    if s<=6:
        pos=sum(c*crude_bridge.B(t,n,s+d) for d,c in a.items() if c>0 and 0<=s+d)
        core.append((s,float(V*(A*crude_bridge.B(t,n,s)+pos)/((A+h(s))*Lv[s]**2))))
print("t",t,"n",n,"A/h(1)=",mult,"exact blended fails at",bad[:5],"; A C+Gamma<=0 from s=",tailstart,"(%.3f t)"%(tailstart/t),"; crude core s<=6:"," ".join("%d:%.3f"%x for x in core))
