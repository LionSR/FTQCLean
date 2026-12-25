from math import sqrt
def run(c,beta,t,S1):
    n=4*t+1; worst=(9,0,0)
    for s in range(1,2*t):
        M=2*t-s; mu=(2*n-2*t-s-1)/(2*t-s+1); kap=c*(2*n-2*t-s-1)/(2*t-s)
        u=t/(c*n-(c+beta)*s+beta); rh=(1-(c+1)*u)**2
        rs=[r for r in range(0,s) if (M-1-r)>=0 and (M-1-r)%2==0]
        def R1(r): return (s-r)*(c-1)/(2*(r+1))
        def R2(r): return 2*r*c*mu/((c-1)*(s-r+1)) if r>=1 else 0
        if s<=S1:
            load={}
            for r in rs:
                for k in [r+1]+([r-1] if r>=1 else []):
                    load[k]=load.get(k,0)+1/(R1(r)+R2(r))
            th=max(load.values()); kind=0
        else:
            g=lambda r: r*(s-r)/((r+1)*(s-r+1))
            th=2*max(min(1/R1(r),1/(2*sqrt(c*mu*g(r)))) if r>=1 else 1/R1(r) for r in rs); kind=1
        m=rh-((c+1)*(1-rh)*(1+th)/(kap-1)+(2-rh)*th)
        worst=min(worst,(m,s,kind))
    return worst
for c in [15]:
  for S1 in [40,10**9]:
    for t in [5,20,60,150,400,1000]:
        print(c,"S1",S1,"t",t,"worst margin %.4f at s=%d (kind %d)"%run(c,3,t,S1),flush=True)
