# generic incidence-based sweep simulator. Lattices: cubic open (Suppl. Note 2) and rhombic dodecahedral (RD), with chosen boundaries
import numpy as np, itertools, sys
SG=list(itertools.product((1,-1),repeat=3))
class Lat:
    def __init__(s,verts,edges,faces,vecs,basepairs):
        # verts: dict pos->id ; edges: dict frozenset ids->id ; faces: list of edge-id lists ; vecs[v]: dict edge id->direction ; basepairs(v): list of (face id,[edges at v],[dirs])
        s.nv=len(verts);s.ne=len(edges);s.nf=len(faces);s.verts=verts
        s.fe=np.full((s.nf,4),s.ne);  # padded
        for f,es in enumerate(faces): s.fe[f,:len(es)]=es
        s.deg=8; s.ve=np.full((s.nv,8),s.ne); s.vd={}
        for v in range(s.nv):
            for k,(e,d) in enumerate(vecs[v].items()): s.ve[v,k]=e; s.vd[v,k]=d
        s.bp=basepairs; s.tab={}
    def syn(s,E):
        x=np.zeros(s.ne+1,np.int8); idx=np.nonzero(E)[0]
        np.add.at(x,s.fe[idx].ravel(),1); x&=1; x[s.ne]=0; return x
    def table(s,w):
        if w in s.tab: return s.tab[w]
        T=np.full((s.nv,256,3),s.nf)
        for v in range(s.nv):
            ds=[s.vd.get((v,k)) for k in range(8)]
            fw=[k for k in range(8) if ds[k] is not None and np.dot(ds[k],w)>0]
            base=[]
            for f,dirs,kset in s.bp[v]:
                if all(np.dot(d,w)>0 for d in dirs): base.append((f,sum(1<<k for k in kset)))
            best={}
            for n in range(1,len(base)+1):
                for c in itertools.combinations(base,n):
                    m=0
                    for _,b in c: m^=b
                    if m and m not in best: best[m]=[f for f,_ in c][:3]
            for m,fs in best.items(): T[v,m,:len(fs)]=fs
        s.tab[w]=T; return T
    def step(s,E,w,p,q,rng):
        if p: E=E^(rng.random(s.nf)<p)
        x=s.syn(E)
        if q: x[:s.ne]^=(rng.random(s.ne)<q)
        code=(x[s.ve]*(1<<np.arange(8))).sum(1)
        fl=s.table(w)[np.arange(s.nv),code].ravel(); fl=fl[fl<s.nf]
        E=E.copy(); np.logical_xor.at(E,fl,True); return E
def cubic(Lx,Ly,Lz,rough=(True,True),perxy=False):
    # vertices [0,Lx]x[0,Ly]x[0,Lz-1]; faces and edges in the planes x=0,Lx (y=0,Ly) removed if rough; else periodic in that direction
    nx=Lx+1 if rough[0] else Lx; ny=Ly+1 if rough[1] else Ly
    V={p:i for i,p in enumerate(itertools.product(range(nx),range(ny),range(Lz)))}
    def nxt(p,i):
        q=list(p); q[i]+=1
        if i==0 and not rough[0]: q[0]%=Lx
        if i==1 and not rough[1]: q[1]%=Ly
        q=tuple(q); return q if q in V else None
    inpl=lambda pts: (rough[0] and (all(q[0]==0 for q in pts) or all(q[0]==Lx for q in pts))) or (rough[1] and (all(q[1]==0 for q in pts) or all(q[1]==Ly for q in pts)))
    Ed={};vecs=[{} for _ in V]
    for p in V:
        for i in range(3):
            q=nxt(p,i)
            if q and not inpl([p,q]):
                k=len(Ed);Ed[(p,i)]=k; d=[0]*3;d[i]=1; vecs[V[p]][k]=tuple(d); d[i]=-1; vecs[V[q]][k]=tuple(d)
    faces=[];finfo=[];bp=[[] for _ in V]
    for p in V:
        for i,j in ((0,1),(0,2),(1,2)):
            a=nxt(p,i);b=nxt(p,j)
            if not a or not b: continue
            c=nxt(a,j)
            if inpl([p,a,b,c]): continue
            es=[Ed.get(t) for t in ((p,i),(p,j),(a,j),(b,i))]; f=len(faces); faces.append([e for e in es if e is not None]); finfo.append((p,i,j))
            for v,si,sj in ((p,1,1),(a,-1,1),(b,1,-1),(c,-1,-1)):
                di=[0]*3;di[i]=si;dj=[0]*3;dj[j]=sj
                ks=[k for k,e in enumerate(vecs[V[v]]) if e in faces[f]]
                bp[V[v]].append((f,[tuple(di),tuple(dj)],v))
    for v in range(len(V)):
        o=list(vecs[v]); bp[v]=[b for b in ((f,ds,[k for k,e in enumerate(o) if e in faces[f]]) for f,ds,_ in bp[v]) if len(b[2])==2]
    L=Lat(V,Ed,faces,vecs,bp); L.finfo=finfo; return L
if __name__=="__main__":
    rng=np.random.default_rng(5)
    # cubic open lattice of Suppl. Note 2
    L=9; C=cubic(L,L,L); print("cubic",C.nv,C.ne,C.nf)
    lay=np.array([0 if i==0 and p[0]==0 else 1 if i==0 and p[0]==L-1 else 2 if j==2 and False else 9 for p,i,j in C.finfo])
    # smooth layer: xy faces with z=0
    sm=np.array([(i,j)==(0,1) and p[2]==0 for p,i,j in C.finfo])
    for name,w in (("w=(+,+,+)",(1,1,1)),("w=(+,+,-)",(1,1,-1))):
        E=np.zeros(C.nf,bool)
        for t in range(1,1601):
            E=C.step(E,w,.003,.003,rng)
            if t in (50,200,800,1600): print(name,"t",t,"density rough x=0: %.3f  rough x=L: %.3f  smooth z=0 xy: %.3f  z=L-1 xy: %.3f bulk %.4f"%(E[lay==0].mean(),E[lay==1].mean(),E[sm].mean(),E[np.array([(i,j)==(0,1) and p[2]==L-1 for p,i,j in C.finfo])].mean(),E[np.array([(2<p[0]<6 and 2<p[1]<6 and 2<p[2]<6) for p,i,j in C.finfo])].mean()),flush=True)
