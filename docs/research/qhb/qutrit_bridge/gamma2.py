import sys
from fractions import Fraction as Fr
import bridge
def prof(t,n):
    P=bridge.kraw_table(n)
    Lv=[sum(P[k][i] for k in range(t+1)) for i in range(n+1)]
    V=Lv[0]; h=lambda i:(n-i)*(9*i+n+7*t-1)
    f=[h(i)*Lv[i]**2 for i in range(n+1)]; g=[Lv[i]**2 for i in range(n+1)]
    out=[]
    for s in range(1,2*t+1):
        G=sum(f[i]*P[i][s] for i in range(n+1)); C=sum(g[i]*P[i][s] for i in range(n+1))
        L=Lv[s]
        core = float(Fr(V*G,h(s)*L*L*9**n)) if L else 9e9
        tail = float(Fr(-G,h(s)*C)) if C else 0
        out.append((s,core,tail,L>0))
    return out
t=int(sys.argv[1]); n=int(sys.argv[2])
o=prof(t,n)
for s,core,tail,lp in o:
    if s%max(1,t//10)==0 or s>=int(1.8*t): print("s=%d s/t=%.3f core %.3f  -G/(hC) %.3f  L>0 %s"%(s,s/t,core,tail,lp))
