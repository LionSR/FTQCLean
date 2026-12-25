import sys
from fractions import Fraction as Fr
import bridge, crude_bridge
def Lvals(n,t):
    # L(s) for s=0..2t via recurrence columns only
    out=[]
    Q=9
    for s in range(0,2*t+1):
        a,b=1,(Q-1)*n-Q*s; tot=a+(b if t>=1 else 0)
        for i in range(1,t):
            num=((Q-1)*(n-i)+i-Q*s)*b-(Q-1)*(n-i+1)*a
            a,b=b,num//(i+1); tot+=b
        out.append(tot)
    return out
T1,T2,step=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
for t in range(T1,T2+1,step):
    lo=72*t//17+1; hi=(84+373*t-1)//84
    for n in range(lo,hi+1):
        Lv=Lvals(n,t); V=Lv[0]
        wc=(0,0); root=[s for s in range(1,2*t+1) if Lv[s]<=0][:1]
        for s in range(1,2*t+1):
            if Lv[s]==0: wc=(9e9,s); break
            rc=float(Fr(V*crude_bridge.B(t,n,s),Lv[s]**2))
            if rc>wc[0]: wc=(rc,s)
        flag="FAIL" if wc[0]>1 else ""
        print(t,n,"%.3f"%(n/t),"crude %.3f@%d"%wc,"root",root,flag,flush=True)
