from bsim import *
from multiprocessing import Pool
import time
W=[(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1),(-1,1,1),(-1,1,-1),(-1,-1,1),(-1,-1,-1)]
def rdslab(X,m):   # doubled coords: 0<=x<=2X, y,z mod 4m
    P=4*m; red=lambda v:(v[0],v[1]%P,v[2]%P)
    cen=[v for v in itertools.product(range(1,2*X,2),range(1,P,2),range(1,P,2)) if sum(v)%4==1]
    V={};Ed={};vecs=[]
    def vid(v):
        v=red(v)
        if v not in V: V[v]=len(V);vecs.append({})
        return V[v]
    ok=lambda v:0<=v[0]<=2*X
    for c in cen:
        for d in SG:
            v=tuple(a+b for a,b in zip(c,d))
            i,j=vid(c),vid(v);k=len(Ed);Ed[(i,j)]=k;vecs[i][k]=d;vecs[j][k]=tuple(-a for a in d)
    faces=[];bpr=[];seen={};line=[]
    y0,z0=.37,.21
    for c in cen:
        for a in SG:
            for i in range(3):
                if a[i]!=1: continue
                b=list(a);b[i]=-1;b=tuple(b)
                pts=[c,tuple(p+q for p,q in zip(c,a)),tuple(p+q for p,q in zip(c,b)),tuple(p+q+r for p,q,r in zip(c,a,b))]
                if not all(ok(p) for p in pts): continue
                key=frozenset(red(p) for p in pts)
                if key in seen: continue
                f=len(faces);seen[key]=f; ids=[V[red(p)] for p in pts]
                es=[Ed[(ids[0],ids[1])],Ed[(ids[0],ids[2])],Ed[(ids[3],ids[1])],Ed[(ids[3],ids[2])]]
                faces.append(es)
                neg=lambda t:tuple(-x for x in t)
                bpr.append([(ids[0],[a,b]),(ids[3],[neg(a),neg(b)]),(ids[1],[neg(a),b]),(ids[2],[neg(b),a])])
                # does the line (t,y0,z0) cross it?
                A=np.array([[a[1],b[1]],[a[2],b[2]]],float); hit=0
                if abs(np.linalg.det(A))>1e-9:
                    for sy in (-P,0,P):
                        for sz in (-P,0,P):
                            u=np.linalg.solve(A,[y0+sy-c[1],z0+sz-c[2]])
                            if (0<u).all() and (u<1).all(): hit^=1
                line.append(hit)
    bp=[[] for _ in V]
    for f,l in enumerate(bpr):
        for v,ds in l:
            o=list(vecs[v]); bp[v].append((f,ds,[k for k,e in enumerate(o) if e in faces[f]]))
    for v in range(len(V)):
        if len(vecs[v])>8: raise Exception
    L=Lat(V,Ed,faces,vecs,bp); L.line=np.array(line,bool); L.X=X
    px=np.zeros(L.ne);
    for (i,j),k in Ed.items(): px[k]=0
    inv={i:v for v,i in V.items()}
    for (i,j),k in Ed.items(): px[k]=min(inv[i][0],inv[j][0])
    L.px=px; return L
def job(a):
    X,m,p,tau,T,seed,mode=a
    C=rdslab(X,m) if (X,m) not in job.c else job.c[(X,m)]; job.c[(X,m)]=C
    rng=np.random.default_rng(seed);E=np.zeros(C.nf,bool)
    out=[(-1,1,1),(-1,1,-1),(-1,-1,1),(-1,-1,-1)]
    for t in range(T): E=C.step(E,(out[0] if mode=="fixed" else out[(t//tau)%4] if mode=="out4" else W[(t//tau)%8]),p,p,rng)
    x=C.syn(E)[:C.ne]; prof=[x[C.px==d].mean() for d in range(2*X)]
    for r in range(3):
        for w in W:
            for _ in range(8*m+4*X):
                E=C.step(E,w,0,0,rng)
                if not C.syn(E).any(): return (False,bool((E&C.line).sum()%2),prof)
    return (True,False,prof)
job.c={}
if __name__=="__main__":
    t0=time.time()
    C=rdslab(4,2); print("faces",C.nf,"edges",C.ne,"single-face checks",(np.bincount(C.fe.ravel(),minlength=C.ne)[:C.ne]==1).sum(), "line",C.line.sum())
    with Pool(4) as P:
        for mode in ("fixed","out4","all8"):
            for p in (.003,.01):
                for tau in ((0,) if mode=="fixed" else (8,60)):
                    for X,m in ((4,2),(4,4),(4,6),(8,4)):
                        r=P.map(job,[(X,m,p,tau,800,s,mode) for s in range(16)])
                        pr=np.mean([x[2] for x in r],0)
                        print(mode,"p",p,"tau",tau,"X",X,"m",m,"stuck",sum(x[0] for x in r),"logical",sum(x[1] for x in r),"/16 profile"," ".join("%.2f"%v for v in pr),"%.0fs"%(time.time()-t0),flush=True)
