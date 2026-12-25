import sys
from fractions import Fraction as Fr
from exactchain import Cexact, s_F
from tailok import qa
for t,n in [(int(a),int(b)) for a,b in zip(sys.argv[1::2],sys.argv[2::2])]:
    sstar=s_F(t,n)-1
    Cs={s:Cexact(t,n,s) for s in range(0,sstar+4)}
    w=(Fr(-99),0)
    for s in range(2,sstar+1):
        Q=sum(qa(t,n,s,d)*Cs[s+d] for d in (-2,-1,0,1,2))
        H=(n-s)*(9*s+n+7*t-1)
        r=Q/(81*H*Cs[s])
        if r>w[0]: w=(r,s)
    print("t",t,"n",n,"max Gamma/(H C) over core = %.4f at s=%d (Lemma 5 needs <= 2)"%(float(w[0]),w[1]),flush=True)
