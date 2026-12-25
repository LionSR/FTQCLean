# For weight-3+3 BB codes with k>0 (from scan outputs), test the "generic" condition:
# exists delta in D_A with unique representation and delta not in D_B, and symmetric for B.
import itertools, sys
def diffs(S,l,m):
    from collections import Counter
    c=Counter()
    for x,y in itertools.permutations(S,2):
        c[((x[0]-y[0])%l,(x[1]-y[1])%m)]+=1
    return c
def kpos(l,m,A,B):
    # quick k via rank over F2 using python ints
    n2=l*m; idx=lambda i,j:(i%l)*m+(j%m)
    def rows(P,sign):
        R=[]
        for i in range(l):
            for j in range(m):
                r=0
                for (a,b) in P: r|=1<<idx(i+sign*a,j+sign*b)
                R.append(r)
        return R
    HX=[x|(y<<n2) for x,y in zip(rows(A,-1),rows(B,-1))]
    HZ=[x|(y<<n2) for x,y in zip(rows(B,1),rows(A,1))]
    def rank(vs):
        b={}
        for v in vs:
            for p in sorted(b,reverse=True):
                if v>>p&1: v^=b[p]
            if v: b[v.bit_length()-1]=v
        return len(b)
    return 2*n2-rank(HX)-rank(HZ)
tot=0;gen=0;bad=[]
for l,m in [(3,3),(2,6),(3,4),(3,5),(3,6),(4,6),(3,7)]:
    n2=l*m
    for a1,a2 in itertools.combinations(range(1,n2),2):
        for b1,b2 in itertools.combinations(range(1,n2),2):
            A=[(0,0),(a1//m,a1%m),(a2//m,a2%m)]; B=[(0,0),(b1//m,b1%m),(b2//m,b2%m)]
            dA,dB=diffs(A,l,m),diffs(B,l,m)
            c1=any(v==1 and d not in dB for d,v in dA.items())
            c2=any(v==1 and d not in dA for d,v in dB.items())
            if c1 and c2: continue
            if kpos(l,m,A,B)<=0: continue
            bad.append((l,m,A,B))
    print(l,m,'nongeneric with k>0:',len([x for x in bad if x[0]==l and x[1]==m]),flush=True)
import pickle; pickle.dump(bad,open('nongeneric.pkl','wb'))
