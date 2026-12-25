from fractions import Fraction as Fr
from mpmath import mpf, sqrt
import truth
from truth import polymul, polypow
def closed(c,n,t,s):
    if s==1: return mpf(2)/(c-1)
    if s==2: return mpf(4)/(c-1)
    mu=(n-t-mpf(s+1)/2)/(t-mpf(s-1)/2); return 2/sqrt(c*mu*mpf(s-1)/(2*s))
c=63
for label,nf in (("n=4t+1",lambda t:4*t+1),("n=30t",lambda t:30*t),("n=200t",lambda t:200*t)):
    viol=[];
    for t in range(2,14):
        n=nf(t)
        for s in range(1,2*t):
            m=n-s-1; M=2*t-s
            G=polymul(polypow([1,0,c],m,M),polypow([2,c-1],s,M))[:M+1]; G+=[0]*(M+1-len(G))
            true=mpf(G[M-1])/G[M]
            if closed(c,n,t,s)<true: viol.append((t,s,float(true),float(closed(c,n,t,s))))
    print(label,"closed-form theta below true theta:",len(viol),viol[:3])
