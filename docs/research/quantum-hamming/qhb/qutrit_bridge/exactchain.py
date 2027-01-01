"""Exact-C chain (Zhang-Chen Lemma 4 mechanism): R(s+1) <= R(s) iff I_s/C_s >= 2D - D^2, D = 9M/L.
With D <= 9*ubar (our Lemma 3, best beta at s) the requirement is C_s/I_s <= T = 1/(2d - d^2), d = 9 ubar.
Reports max over core s in [2, s*] of (C_s/I_s) * (2d - d^2)  (must be < 1), and R(1), R(2)."""
import sys
from fractions import Fraction as Fr
from math import comb
from tail import Cexact
from survey_tail import s_F
c=8
def HB(B,a,b,k): return 2*c*a-B*b-2*c*k+2*c
def bestB(t,n,s):
    a,b=n-1-s,s-1
    for B in range(2,14):
        if HB(B,a,b,t)>0 and (B-2)*HB(B,a,b,t-1)>=2*(t-1)*(2*c+B): return B
    return None
def Vol(t,n): return sum(8**i*comb(n,i) for i in range(t+1))
def Lval(t,n,s):
    tot=0
    for k in range(t+1):
        tot+=sum((-1)**j*8**(k-j)*comb(s,j)*comb(n-s,k-j) for j in range(k+1))
    return tot
def _main():
  pass
if False:
 for t,n in []:
    sstar=s_F(t,n)-1
    Cs={s:Cexact(t,n,s) for s in range(0,sstar+3)}
    worst=(0,0,0); bad=[]
    for s in range(2,sstar+1):
        B=bestB(t,n,s)
        if B is None: bad.append(s); continue
        ub=Fr(2*t,2*c*n-(2*c+B)*s+B); d=9*ub
        if d>=1: bad.append(s); continue
        I=Cs[s]-Cs[s+1]
        q=Fr(Cs[s],I)*(2*d-d*d)
        if q>worst[0]: worst=(q,s,B)
    V=Vol(t,n)
    R1=Fr(V*Cs[1],Lval(t,n,1)**2); R2=Fr(V*Cs[2],Lval(t,n,2)**2)
    print("t",t,"n",n,"s*",sstar,"max (C/I)(2d-d^2) = %.4f at s=%d (B=%d)"%(float(worst[0]),worst[1],worst[2]),"no-B:",bad[:3],"R(1)=%.3f R(2)=%.3f"%(float(R1),float(R2)),flush=True)
