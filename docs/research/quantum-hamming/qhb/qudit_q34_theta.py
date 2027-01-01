import sys; sys.argv=['x','none']
exec(open('qudit_q34.py').read().replace('if __name__ == "__main__":','if False:').replace('if __name__ == "__main__" and','if False and'))
from fractions import Fraction as Fr
from math import sqrt
def loads(c,n,t,s):
    m, M = n - s - 1, 2 * t - s
    a = lambda j: c ** j * comb(m, j) if 0 <= j <= m else 0
    bt = lambda r: comb(s, r) * (c - 1) ** r * 2 ** (s - r) if 0 <= r <= s else 0
    out=[]
    for r in range(s + 1):
        if M - 1 - r < 0 or (M - 1 - r) % 2: continue
        j = (M - 1 - r) // 2
        R1 = Fr(bt(r + 1), bt(r)) if r + 1 <= s else Fr(0)
        R2 = Fr(bt(r - 1) * a(j + 1), bt(r) * a(j)) if r >= 1 and a(j + 1) else Fr(0)
        # semi-closed: R2 >= with AM-GM replaced by min(1/R1, 1/(2 sqrt(R1 R2)))
        out.append((r,j,R1,R2))
    return out
c,beta=15,Fr(3)
for t in [5,12,30,60,90]:
    n=4*t+1; worstB=worstC=9
    for s in range(1,2*t):
        L=loads(c,n,t,s)
        thB=2*max(1/(R1+R2) for r,j,R1,R2 in L)
        mu=(2*n-2*t-s-1)/(2*t-s+1)
        # semi-closed: per r, exact R1, R2 >= c mu_r g(r)/R1 with mu_r=(m-j)/(j+1), g(r)
        m=n-s-1
        thC=2*max(min(1/float(R1), 1/(2*sqrt(c*(m-j)/(j+1)*r*(s-r)/((r+1)*(s-r+1))))) if r>=1 else 1/float(R1) for r,j,R1,R2 in L)
        M=2*t-s; kap=Fr(c*(2*n-2*t-s-1),2*t-s); rh=rho(c,t,n,s,beta)
        f=lambda th: float(rh-((c+1)*(1-rh)*(1+th)/(kap-1)+(2-rh)*th))
        worstB=min(worstB,f(thB)); worstC=min(worstC,f(Fr(thC)))
    print(t,"2*maxload: %.4f   semi-closed min(1/R1,1/(2sqrt(c mu_r g_r))): %.4f"%(worstB,worstC),flush=True)
t=30;n=4*t+1
bad=[]
for s in range(1,2*t):
    L=loads(c,n,t,s); thB=2*max(1/(R1+R2) for r,j,R1,R2 in L)
    kap=Fr(c*(2*n-2*t-s-1),2*t-s); rh=rho(c,t,n,s,beta)
    m=float(rh-((c+1)*(1-rh)*(1+thB)/(kap-1)+(2-rh)*thB))
    if m<0: bad.append(s)
    thF=frac_theta(c,n,t,s)
    if s in (1,2,3,4,10,30,50): print(s,"2maxload %.4f frac %.4f ratio %.2f"%(float(thB),float(thF),float(thB/thF)))
print("2*maxload fails at s =",bad)
def thetas(c,n,t,s):
    L=loads(c,n,t,s); m=n-s-1
    k = 1 if s<=2 else 2
    exact = k*max(1/(R1+R2) for r,j,R1,R2 in L)
    semi = k*max((min(1/float(R1), 1/(2*sqrt(c*(m-j)/(j+1)*r*(s-r)/((r+1)*(s-r+1))))) if r>=1 else 1/float(R1)) for r,j,R1,R2 in L)
    return exact, semi
for c in [15]:
  for t in [3,5,12,30,60,90,150]:
    n=4*t+1; w=[9,9]
    for s in range(1,2*t):
        kap=Fr(c*(2*n-2*t-s-1),2*t-s); rh=float(rho(c,t,n,s,beta))
        for i,th in enumerate(thetas(c,n,t,s)):
            th=float(th); w[i]=min(w[i], rh-((c+1)*(1-rh)*(1+th)/(float(kap)-1)+(2-rh)*th))
    print(c,t,"exact-load %.4f  semi-closed %.4f"%tuple(w),flush=True)
t=60;n=4*t+1;res=[]
for s in range(1,2*t):
    kap=float(Fr(c*(2*n-2*t-s-1),2*t-s)); rh=float(rho(c,t,n,s,beta))
    ex,_=thetas(c,n,t,s); fr=float(frac_theta(c,n,t,s)); ex=float(ex)
    g=lambda th: rh-((c+1)*(1-rh)*(1+th)/(kap-1)+(2-rh)*th)
    res.append((g(ex),s,ex,fr,g(fr)))
for r in sorted(res)[:5]: print("s=%d 2maxload %.4f frac %.4f margins %.4f %.4f"%(r[1],r[2],r[3],r[0],r[4]))
