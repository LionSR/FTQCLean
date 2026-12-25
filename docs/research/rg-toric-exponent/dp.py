import math
N=6000
INF=10**9
# E[l] = min errors of a solid block of length exactly l completed at scale < current rho
E=[INF]*(N+1)
for l in range(1,N+1): E[l]=l
best=[]
t=0
while 2**t < N:
    rho=2**t
    newE=E[:]
    # merge two blocks (completed before scale rho) with lengths > rho, gap g<=rho
    # suffix-min trick: for fixed l1, choose l2 and g
    cand=[ (E[l],l) for l in range(rho+1,N+1) if E[l]<INF]
    # prune: keep Pareto (length, errors)
    cand.sort()
    pareto=[]
    for e,l in sorted(cand,key=lambda x:(x[0],-x[1])):
        if not pareto or l>pareto[-1][1]:
            pareto.append((e,l))
    for e1,l1 in pareto:
        for e2,l2 in pareto:
            L_=l1+l2+rho
            if L_<=N and e1+e2<newE[L_]:
                newE[L_]=e1+e2
    E=newE
    t+=1
# min errors for length >= l
m=[INF]*(N+2)
for l in range(N,0,-1): m[l]=min(E[l],m[l+1])
for l in [16,64,256,1024,4096]:
    print(l,m[l], math.log(m[l])/math.log(l))
pts=[(l,m[l]) for l in [500,1000,2000,4000,6000]]
for (a,ea),(b,eb) in zip(pts,pts[1:]):
    print(a,b,math.log(eb/ea)/math.log(b/a))
print([ (l,m[l]) for l in [5,9,17,33,65,129,257,513,1025,2049,4097]])
