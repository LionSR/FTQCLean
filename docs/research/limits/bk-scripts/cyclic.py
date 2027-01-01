import sys, math, itertools
from gcode import graph_code2, thr
for n in range(int(sys.argv[1]),int(sys.argv[2])+1):
    best={'T':(1,None),'H':(1,None)}
    shifts=range(1,n//2+1)
    hpats={0,(1<<n)-1,int('01'*n,2)&((1<<n)-1),int('001'*n,2)&((1<<n)-1)}
    for S in itertools.product([0,1],repeat=len(shifts)):
        D=[s for s,b in zip(shifts,S) if b]
        if not D: continue
        adj=[[] for _ in range(n+1)]
        for i in range(n):
            for s in D:
                j=(i+s)%n
                if j+1 not in adj[i+1] and j!=i: adj[i+1].append(j+1); adj[j+1].append(i+1)
        for i in range(1,n+1): adj[0].append(i); adj[i].append(0)
        for hp in hpats:
            C=graph_code2(n,adj,hp)
            if C is None: continue
            for m in 'TH':
                t=thr(C,m)
                if t<best[m][0]: best[m]=(t,(D,hp))
    print("n",n,"T",round(best['T'][0],6),best['T'][1],"H",round(best['H'][0],6),best['H'][1],flush=True)
