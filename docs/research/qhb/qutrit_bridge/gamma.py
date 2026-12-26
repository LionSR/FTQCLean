import sys
from fractions import Fraction as Fr
import bridge
def run(t,n):
    P=bridge.kraw_table(n)
    Lv=[sum(P[k][i] for k in range(t+1)) for i in range(n+1)]
    V=Lv[0]; h=lambda i:(n-i)*(9*i+n+7*t-1)
    f=[h(i)*Lv[i]**2 for i in range(n+1)]; g=[Lv[i]**2 for i in range(n+1)]
    rows=[]
    for s in range(1,2*t+1):
        G=sum(f[i]*P[i][s] for i in range(n+1)); C=sum(g[i]*P[i][s] for i in range(n+1))
        rows.append((s,G,C,Lv[s]))
    # sign change of Gamma
    neg=[s for s,G,C,L in rows if G<0]
    s0=neg[0] if neg else None
    # core: max V*G/(h L^2) for s < s0 ; tail: min -G/(h(s) C) for s >= s0
    core=max(float(Fr(V*G,h(s)*L*L*9**n)) for s,G,C,L in rows if (s0 is None or s<s0) and L!=0)
    tail=min((float(Fr(-G,h(s)*C)) for s,G,C,L in rows if s0 and s>=s0 and C>0),default=None)
    pos_after=[s for s,G,C,L in rows if s0 and s>s0 and G>=0]
    return s0,core,tail,pos_after[:3]
for t in map(int,sys.argv[1:]):
    lo=72*t//17+1; hi=(84+373*t-1)//84
    for n in sorted({lo,(lo+hi)//2,hi}):
        s0,core,tail,pa=run(t,n)
        print("t",t,"n",n,"n/t %.3f"%(n/t),"Gamma<0 from s=%s (s/t=%.3f)"%(s0,s0/t if s0 else -1),"core max %.3f"%core,"tail min -G/(hC) %s"%(("%.4f"%tail) if tail is not None else None),"G>=0 after:",pa,flush=True)
