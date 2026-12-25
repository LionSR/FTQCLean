"""Zhang-Chen qutrit bridge: f_i = h(i) L(i)^2, h(i) = (n-i)(9i+n+7t-1).
Phi_s = h(s) L(s)^2 - V Gamma_s >= 0 (1<=s<=2t), Gamma_s <= 0 (s>2t), Gamma_s = 9^-n sum_i f_i P_i(s).
Reports normalized margins: rho_s = V Gamma_s / (h(s) L(s)^2) (need <= 1), and the plain ratio
R_s = V C_s / L(s)^2 (unfiltered)."""
import sys
from math import comb
from fractions import Fraction as Fr
Q=9; q1=Q-1
def kraw_table(n):
    # three-term recurrence in i: (i+1)K_{i+1}(s) = ((Q-1)(n-i) + i - Q s) K_i(s) - (Q-1)(n-i+1) K_{i-1}(s)
    P=[[0]*(n+1) for _ in range(n+1)]
    for s in range(n+1):
        P[0][s]=1
        if n>=1: P[1][s]=(Q-1)*n-Q*s
        for i in range(1,n):
            num=((Q-1)*(n-i)+i-Q*s)*P[i][s]-(Q-1)*(n-i+1)*P[i-1][s]
            assert num%(i+1)==0
            P[i+1][s]=num//(i+1)
    return P
def kraw_table_slow(n):
    # P[i][s] = K_i(s), via recurrence in i: (i+1)K_{i+1}(s) = ((Q-1)(n-i) - (Q-2) i ... ) use direct generating fn
    # direct: K_i(s) = sum_a (-1)^a q1^(i-a) C(s,a) C(n-s,i-a)
    P=[[0]*(n+1) for _ in range(n+1)]
    for s in range(n+1):
        # coefficients of (1-x)^s (1+q1 x)^(n-s)
        A=[(-1)**a*comb(s,a) for a in range(s+1)]
        B=[comb(n-s,b)*q1**b for b in range(n-s+1)]
        # convolution
        for a,x in enumerate(A):
            if x==0: continue
            for b,y in enumerate(B):
                P[a+b][s]+=x*y
    return P
def run(t,n):
    P=kraw_table(n)
    Lv=[sum(P[k][i] for k in range(t+1)) for i in range(n+1)]
    V=Lv[0]
    h=lambda i:(n-i)*(9*i+n+7*t-1)
    f=[h(i)*Lv[i]**2 for i in range(n+1)]
    g=[Lv[i]**2 for i in range(n+1)]
    N9=Q**n
    worst=None; worstR=None; badG=[]
    for s in range(1,n+1):
        G=sum(f[i]*P[i][s] for i in range(n+1))   # = 9^n Gamma_s
        C=sum(g[i]*P[i][s] for i in range(n+1))   # = 9^n C_s
        if s<=2*t:
            den=h(s)*Lv[s]**2*N9
            r=Fr(V*G,den) if den>0 else None
            if r is None or (worst is None or r>worst[0]): worst=(r,s)
            R=Fr(V*C,Lv[s]**2*N9) if Lv[s]!=0 else None
            if R is None or worstR is None or R>worstR[0]: worstR=(R,s)
        else:
            if G>0: badG.append(s)
    return worst,worstR,badG
if __name__=="__main__":
    for t in map(int,sys.argv[1:]):
        lo=72*t//17+1; hi=(84+373*t-1)//84   # 72t/17 < n < 1+373t/84
        ns=sorted(set([lo,(lo+hi)//2,hi]))
        for n in ns:
            if n<lo or n>hi: continue
            w,wR,bG=run(t,n)
            fw=lambda x: "%.4f@s=%d"%(float(x[0]),x[1]) if x and x[0] is not None else str(x)
            print("t",t,"n",n,"n/t %.3f"%(n/t),"filtered max VGamma/(hL^2)",fw(w),"| plain max VC/L^2",fw(wR),"| Gamma>0 beyond 2t:",bG[:3],flush=True)
