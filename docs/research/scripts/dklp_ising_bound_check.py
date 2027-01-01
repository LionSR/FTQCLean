"""Exact check, on a 4 x 4 box with zeros outside, of the density bound and of the invariance used in
docs/research/surface-memory/dklp_open_questions.md, Section 3.3, steps 2 and 3."""
import numpy as np, math
# box R x R, zeros outside; weight exp(h*sum(sigma) - 2J*#disagreeing edges)
R=4; N=1<<(R*R); idx=np.arange(N)
b=np.array([(idx>>k)&1 for k in range(R*R)]).reshape(R,R,N).astype(np.int8)
g=np.zeros((R+2,R+2,N),np.int8); g[1:-1,1:-1]=b
D=(g[1:,1:-1]!=g[:-1,1:-1]).sum((0,1))+(g[1:-1,1:]!=g[1:-1,:-1]).sum((0,1))
S=2*b.sum((0,1)).astype(int)-R*R
for h in (.05,.3,1.,2.):
  for J in (.3,1.,2.):
    w=np.exp(h*S-2*J*D); m=(w*S).sum()/w.sum()/R**2
    lo=1-(8*J*R+2*R*(R+1)*math.exp(-2*J))/(h*R*R)
    # invariance under a checkerboard class update with log-odds 2h+4J(n-2)
    pi=w/w.sum(); q=pi.copy()
    for i in range(R):
      for j in range(R):
        if (i+j)%2==0:
          n=g[i,j+1]+g[i+2,j+1]+g[i+1,j]+g[i+1,j+2]; P=1/(1+np.exp(-(2*h+4*J*(n-2))))
          k=i*R+j; t=q+q[idx^(1<<k)]; q=np.where(b[i,j]==1,P*t,(1-P)*t)
    print(h,J,round(m,4),'>=',round(lo,4),m>=lo,'inv err',abs(q-pi).max())
