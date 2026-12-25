"""Statement 36 steps 2-5 simulated with the referee's 3D code: noise of step 2, then noiseless sweeps."""
import sys, random, itertools
from cubic_height import lattice, wall, read_heights, step, syndrome
from code import rank_basis, reduce
L,H,p,tau,runs=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5])
Vs,E,F=lattice(L,H); Fl=sorted(F); fid={f:i for i,f in enumerate(Fl)}
# nontriviality of S: not in span of cube stabilisers
cubes=[]
for x in range(L):
  for y in range(L):
    for z in range(H-1):
      fs=[((x,y,z),0,1),((x,y,z+1),0,1),((x,y,z),0,2),((x,y+1,z),0,2),((x,y,z),1,2),((x+1,y,z),1,2)]
      cubes.append(sum(1<<fid[f] for f in fs if f in F))
z0=H//2; S=wall([L]*L,z0)
print('S syndrome',len(syndrome(S,E)),'S in span of cubes:',reduce(sum(1<<fid[f] for f in S),rank_basis(cubes))==0)
W8=list(itertools.product((1,-1),repeat=3)); first_up=min(k for k,w in enumerate(W8) if w[1]==1)
for run in range(runs):
    rnd=random.Random(run); n=[0]*L; err=wall(n,z0); ok=True
    for j in range(1,L+1):
        for k,w in enumerate(W8):
            for t in range(tau):
                if k==first_up:
                    for x in range(L):
                        if n[x]<j and rnd.random()<p: err=err|{((x,n[x],z0),0,1)}; n[x]+=1
                err=step(err,w,E,F); n=read_heights(err,L,z0)
                if n is None: ok=False
    deficit=sum(L-v for v in n)
    # noiseless sweeps afterwards: 8 directions x 3L rounds
    for w in W8:
        for t in range(3*L): err=step(err,w,E,F)
    n2=read_heights(err,L,z0)
    print('run',run,'form kept',ok,'min height after noise',min(n),'missing faces',deficit,'after noiseless sweeps: heights min',min(n2),'syndrome',len(syndrome(err,E)),'equals S',err==S)
