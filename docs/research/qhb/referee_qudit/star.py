from mpmath import mp, mpf, sqrt
mp.dps=50
beta=mpf(5)/2
def theta_closed(c,n,t,s):
    if s==1: return mpf(2)/(c-1)
    if s==2: return mpf(4)/(c-1)
    mu=(n-t-mpf(s+1)/2)/(t-mpf(s-1)/2); g=mpf(s-1)/(2*s)
    return 2/sqrt(c*mu*g)
def margin(c,n,t,s):
    ub=mpf(t)/(c*n-(c+beta)*s+beta); rho=(1-(c+1)*ub)**2
    kap=mpf(c)*(2*n-2*t-s-1)/(2*t-s); th=theta_closed(c,n,t,s)
    rhs=(c+1)*(1-rho)*(1+th)/(kap-1)+(2-rho)*th
    return rho-rhs
# Region I at c=63
c=63; worst=(9,None)
for t in range(1,61):
    n=4*t+1
    for s in range(1,2*t):
        m=margin(c,n,t,s)
        if m<worst[0]: worst=(m,(t,s))
print("Region I c=63 min margin:",mp.nstr(worst[0],8),worst[1])
# Region II
T=60; S1=40; K=2000
def regionII(c,K):
    worst=(9,None)
    for i in range(K):
        x0=mpf(2)*i/K; x1=mpf(2)*(i+1)/K
        rho=(1-(c+1)/(4*c-(c+beta)*x1))**2
        kap=c*(6-x0)/(2-x0)
        mu=1+4/(2-x0+mpf(1)/T)
        ths=[]
        smin=x0*T   # s > x0*T for t > T
        if smin<1: ths.append(mpf(2)/(c-1))
        if smin<2: ths.append(mpf(4)/(c-1))
        for s in range(3,S1+1):
            if s>smin: ths.append(2/sqrt(c*mu*mpf(s-1)/(2*s)))
        ths.append(2/sqrt(c*mu*(1-mpf(1)/S1)/2))
        th=max(ths)
        rhs=(c+1)*(1-rho)*(1+th)/(kap-1)+(2-rho)*th
        m=rho-rhs
        if m<worst[0]: worst=(m,(float(x0),float(x1)))
    return worst
w=regionII(63,K); print("Region II c=63 min margin:",mp.nstr(w[0],8),w[1])
# monotonicity in c of the closed-form margin (sample)
for cc in (63,80,120,255,1000):
    print("c",cc,"RegionI min (t<=40):",mp.nstr(min(margin(cc,4*t+1,t,s) for t in range(1,41) for s in range(1,2*t)),6),
          " RegionII min:",mp.nstr(regionII(cc,500)[0],6))
