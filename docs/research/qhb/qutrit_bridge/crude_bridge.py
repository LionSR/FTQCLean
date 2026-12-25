import sys
from math import comb
from fractions import Fraction as Fr
import bridge
c=8
def B(t,n,s):
    tot=0
    for r in range(s+1):
        for j in range(n-s+1):
            if s+r+2*j>2*t: break
            tot+=comb(n-s,j)*comb(s,r)*(c-1)**r*2**(s-r)*c**j
    return tot
def run(t,n):
    P=bridge.kraw_table(n)
    Lv=[sum(P[k][i] for k in range(t+1)) for i in range(n+1)]
    V=Lv[0]
    worst=(Fr(0),0); signch=[s for s in range(1,2*t+1) if Lv[s]<=0]
    for s in range(1,2*t+1):
        if Lv[s]==0: worst=(Fr(10**9),s); break
        r=Fr(V*B(t,n,s),Lv[s]**2)
        if r>worst[0]: worst=(r,s)
    return worst,signch[:3]
for t in map(int,sys.argv[1:]):
    n=72*t//17+1
    w,sc=run(t,n)
    print("t",t,"n",n,"n/t %.3f"%(n/t),"crude max VB/L^2 %.4f at s=%d"%(float(w[0]),w[1]),"L<=0 at",sc,flush=True)
