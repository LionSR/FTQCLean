import sys
def sim(Estr, v, T=400):
    N=len(Estr); E=[int(c) for c in Estr]; S=N+1
    anyon=lambda E: [ (E[x] if x<N else 0) ^ (E[x-1] if x>0 else 0) for x in range(S)]
    A=anyon(E); mp=[0]*S; mm=[0]*S; spans=[]; hist=[]
    for t in range(T):
        xs=[x for x in range(S) if A[x]]
        if not xs: break
        spans.append(xs[-1]-xs[0])
        for k in range(v):
            mp=[1 if r>0 and A[r-1] else (mp[r-1]+1 if r>0 and mp[r-1] else 0) for r in range(S)]
            mm=[1 if r<S-1 and A[r+1] else (mm[r+1]+1 if r<S-1 and mm[r+1] else 0) for r in range(S)]
        d={}
        for x in xs:
            if mm[x] and (mp[x]==0 or mm[x]<mp[x]): d[x]=1
            elif mp[x] and (mm[x]==0 or mp[x]<mm[x]): d[x]=-1
            else: d[x]=0
        hist.append((t,xs,{x:(mp[x],mm[x],d[x]) for x in xs}))
        lo,hi=xs[0],xs[-1]
        for x in (lo,hi):
            out=(x==hi and d[x]==1) or (x==lo and d[x]==-1)
            if out and lo!=hi:
                for tau in range(t+1):
                    th=(t-tau+1)*v
                    if (mp[x]==0 or mp[x]>th) and (mm[x]==0 or mm[x]>th):
                        r=(t-tau)*(v-1)/spans[tau] if spans[tau] else 0
                        if r>=1: print(f"X late: t={t} x={x} ({'R' if x==hi else 'L'}) m+={mp[x]} m-={mm[x]} tau={tau} span_tau={spans[tau]} ratio={r:.3f} anyons={xs}")
                        break
        fl=set()
        for x in xs:
            if d[x]==1: fl.add(x)
            if d[x]==-1: fl.add(x-1)
        for r in fl: E[r]^=1
        A=anyon(E)
    return hist
h=sim(sys.argv[1], int(sys.argv[2]))
if len(sys.argv)>3:
    for (t,xs,info) in h[:int(sys.argv[3])]:
        print(t, ' '.join(f"{x}:{info[x][0]}/{info[x][1]}{'><'[info[x][2]==-1] if info[x][2] else '.'}" for x in xs))
