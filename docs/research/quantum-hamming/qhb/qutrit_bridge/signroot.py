import sys
from fractions import Fraction as Fr
from tail import Cexact
from gop_lib import coeffs
from corelarge import Lcol
for t,n in [(int(a),int(b)) for a,b in zip(sys.argv[1::2],sys.argv[2::2])]:
    root=next((s for s in range(int(1.7*t),2*t+1) if Lcol(n,t,s)<=0),None)
    sign=None
    for s in range(int(1.7*t),2*t+1):
        a=coeffs(n,t,s)
        tot=sum(cf*Cexact(t,n,s+d) for d,cf in a.items() if s+d>=0)
        if tot<=0: sign=s; break
    print("t",t,"n",n,"n/t %.3f"%(n/t),"Gamma<=0 from s=%s (%.4f t)"%(sign,sign/t),"; L<=0 from s=%s (%s)"%(root,("%.4f t"%(root/t)) if root else "-"),flush=True)
