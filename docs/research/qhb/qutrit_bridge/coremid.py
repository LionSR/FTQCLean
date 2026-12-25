import sys
from fractions import Fraction as Fr
from gop_lib import coeffs
from corelarge import Lcol, B
t,n=int(sys.argv[1]),int(sys.argv[2])
V=Lcol(n,t,0); h=lambda i:(n-i)*(9*i+n+7*t-1)
for x in [float(a) for a in sys.argv[3:]]:
    s=int(x*t); a=coeffs(n,t,s); L=Lcol(n,t,s)
    pos=sum(cf*B(t,n,s+d) for d,cf in a.items() if cf>0)
    plain=Fr(V*B(t,n,s),L*L)
    print("t",t,"s=%d (%.3f t)"%(s,s/t),"crude+ core %.4g"%float(V*pos/(h(s)*L*L)),"plain crude VB/L^2 %.4g"%float(plain),flush=True)
