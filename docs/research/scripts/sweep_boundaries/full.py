import numpy as np,itertools,sys
from bsim import *
def rdfull(L,single):
    ctr_ok=lambda c:0<c[0]<2*(L-1) and 0<c[1]<2*(L+1) and 0<c[2]<2*L
    cor_ok=lambda v:0<=v[0]<=2*(L-1) and 0<v[1]<2*(L+1) and 0<v[2]<2*L
    cen=[v for v in itertools.product(range(2*L-1),range(2*L+3),range(2*L+1)) if all(x%2 for x in v) and sum(v)%4==1 and ctr_ok(v)]
    V={};Ed={};vecs=[]
    def vid(v):
        if v not in V: V[v]=len(V);vecs.append({})
        return V[v]
    for c in cen:
        for d in SG:
            v=tuple(a+b for a,b in zip(c,d))
            if not cor_ok(v): continue
            i,j=vid(c),vid(v);k=len(Ed);Ed[(c,v)]=k;vecs[i][k]=d;vecs[j][k]=tuple(-a for a in d)
    faces=[];info=[];bpr=[];seen=set();cs=set(cen);neg=lambda t:tuple(-x for x in t)
    for c in cen:
        for a in SG:
            for i in range(3):
                if a[i]!=1: continue
                b=list(a);b[i]=-1;b=tuple(b); A,B,D=[tuple(p+q for p,q in zip(c,t)) for t in (a,b,tuple(x+y for x,y in zip(a,b)))]
                key=frozenset((c,A,B,D))
                if key in seen or D not in cs or not all(0<=v[0]<=2*(L-1) for v in (A,B)): continue
                es=[Ed[(u,v)] for u in (c,D) for v in (A,B) if (u,v) in Ed]
                if not es: continue
                seen.add(key);faces.append(es);info.append((c,A,B,D))
                bpr.append([(c,[a,b]),(D,[neg(a),neg(b)]),(A,[neg(a),b]),(B,[neg(b),a])])
    bp=[[] for _ in V]
    for f,l in enumerate(bpr):
        for v,ds in l:
            if v not in V: continue
            o=list(vecs[V[v]]); ks=[k for k,e in enumerate(o) if e in faces[f]]
            if len(ks)==2 or (single and len(ks)==1): bp[V[v]].append((f,ds,ks))
    C=Lat(V,Ed,faces,vecs,bp); C.info=info; return C
def relax(C,E,w,n=300):
    rng=None
    for t in range(n):
        E2=C.step(E,w,0,0,rng)
        if (E2==E).all(): return E,t
        E=E2
    return E,None
if __name__=="__main__":
    L=6
    W8=list(itertools.product((1,-1),repeat=3))
    for single in (False,True):
        C=rdfull(L,single); st={}
        for f,(c,A,B,D) in enumerate(C.info):
            if len(set(C.fe[f]))==4 and C.ne not in C.fe[f]: continue
            pts=[v for v in (A,B) if v not in C.verts]
            side={('y-' if v[1]==0 else 'y+' if v[1]==2*(L+1) else '')+('z-' if v[2]==0 else 'z+' if v[2]==2*L else '') for v in pts}
            for w in W8:
                E=np.zeros(C.nf,bool);E[f]=1;E,_=relax(C,E,w)
                if C.syn(E).any():
                    for sd in side: st.setdefault((sd,),set()).add(w)
        print("single edge rule",single,"faces",C.nf,{k[0]:sorted(v) for k,v in st.items()})
