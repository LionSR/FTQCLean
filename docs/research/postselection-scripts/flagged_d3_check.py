"""Phase-1 check of the Z-flagged d = 3 double check of Chan, Strikis, Sun, Cai
(arXiv:2609.17706, Section 6, Figure 8; gate list from the Crumble code in the Figure 8 caption,
S/S-dagger read as T/T-dagger as Section 2.3 prescribes). See cultivation_coherent_circuit.md, section 11.

* Pauli frames (linear): 912 single faults, 218 survive the postselection (root MX, flag Z
  measurements, partner MX); all pass the support criterion (no nonzero Hamming codeword in the
  data support of F or F X^7). Pairs: 33674 survive; 90 fail the support criterion but pass the
  finer T-expansion test (k >= 1), and an exact 15-qubit state vector gives them wrong component
  0. Random fault triples give wrong component ||m||/2, as expected at fault distance 3.
"""
import itertools, time
D=[0,3,6,8,10,12,13]; PART=[1,2,5,7,11,14]; FL=[4,9]
plaq=[[0,3,6,10],[3,6,8,12],[6,10,12,13]]
L=[('cx',[(1,0),(11,10),(7,8),(5,6),(2,3),(14,13)]),('cx',[(3,4),(6,9)]),('cx',[(6,4),(11,9)]),
   ('cx',[(3,1),(6,7),(11,14)]),('cx',[(6,3),(11,12)]),('cx',[(6,11)]),('mx',[6]),
   ('cx',[(6,11)]),('cx',[(6,3),(11,12)]),('cx',[(3,1),(6,7),(11,14)]),('cx',[(6,4),(11,9)]),
   ('cx',[(3,4),(6,9)]),('cx',[(1,0),(11,10),(7,8),(14,13),(5,6),(2,3)])]
def prop(start,x,z):
    syn=0  # bit0: root, bits for flags/partners added at end
    for name,ops in L[start:]:
        if name=='cx':
            for c,t in ops:
                if x>>c&1: x^=1<<t
                if z>>t&1: z^=1<<c
        else:
            q=ops[0]; syn^=(z>>q)&1; x&=~(1<<q); z&=~(1<<q)
    for i,f in enumerate(FL): syn^=((x>>f)&1)<<(1+i)
    for i,p in enumerate(PART): syn^=((z>>p)&1)<<(3+i)
    dm=sum(1<<q for q in D)
    return syn, x&dm, z&dm
P=[(1,0),(1,1),(0,1)]
faults=[]
for start in range(len(L)+1):
    alive=list(range(15))
    if start==0: alive=[q for q in alive if q not in FL]  # flags prepared with layer 1
    prev=L[start-1] if start>0 else None
    for q in alive:
        if prev and prev[0]=='mx' and q in prev[1]: pass  # after MX+RX: fault on reset |+> qubit is fine
        for xb,zb in P: faults.append((start,xb<<q,zb<<q))
    if prev and prev[0]=='cx':
        for c,t in prev[1]:
            for a,b in itertools.product(P,P):
                faults.append((start,(a[0]<<c)|(b[0]<<t),(a[1]<<c)|(b[1]<<t)))
print('faults',len(faults))
dm=sum(1<<q for q in D)
ker=[]
for m in range(1,1<<7):
    v=sum(1<<D[i] for i in range(7) if m>>i&1)
    if all(bin(v & sum(1<<q for q in p)).count('1')%2==0 for p in plaq): ker.append(v)
def ok(S): return all(v & S != v for v in ker)
def passes(syn,a,b):
    return syn!=0 or ok(a|b) or ok((dm^a)|b)
fr=[prop(*f) for f in faults]
bad1=[i for i,(s,a,b) in enumerate(fr) if not passes(s,a,b)]
print('single failures',len(bad1), 'survivors',sum(1 for s,a,b in fr if s==0))
t=time.time(); bad2=0; surv2=0
for i in range(len(fr)):
    s1,a1,b1=fr[i]
    for j in range(i):
        s2,a2,b2=fr[j]
        s=s1^s2
        if s==0:
            surv2+=1
            if not passes(0,a1^a2,b1^b2): bad2+=1
print('pair failures',bad2,'surviving pairs',surv2, time.time()-t)
# finer T-expansion test (k>=1): X^a Z^(C xor b), C subset a, modulo stabilizers, nontrivial logical?
stab=[0]
for p in plaq:
    g=sum(1<<q for q in p); stab=stab+[s^g for s in stab]
def harmful(a,b):
    for lx,lz in [(1,0),(0,1),(1,1)]:
        if any((s^a^(dm if lx else 0))==0 for s in stab) and any(((s^b^(dm if lz else 0)) & (dm^a))==0 for s in stab):
            return True
    return False
def fine(a,b): return (not harmful(a,b)) or (not harmful(dm^a,b))
bad2f=0; ex=None
for i in range(len(fr)):
    s1,a1,b1=fr[i]
    for j in range(i):
        s2,a2,b2=fr[j]
        if s1^s2==0 and not passes(0,a1^a2,b1^b2):
            if not fine(a1^a2,b1^b2):
                bad2f+=1; ex=(faults[i],faults[j],bin(a1^a2),bin(b1^b2))
print('pairs failing the fine test',bad2f, ex)
import numpy as np
w=np.exp(1j*np.pi/4); N=1<<15; idx=np.arange(N)
Tset=[3,10,12]
def tl(v,inv):  # first layer L: T on Tset, Tdag on others data; inv -> L^dagger
    ph=np.ones(N,complex)
    for q in D:
        e = (1 if q in Tset else -1)*(-1 if inv else 1)
        ph*=np.where((idx>>q)&1, w**e, 1)
    return v*ph
def X(v,q): return v[idx^(1<<q)]
def Z(v,q): return v*(1-2*((idx>>q)&1))
def cx(v,c,t): return v[idx ^ (((idx>>c)&1)<<t)]
# code space on data (others: partners |+>, flags |0>): build data 7-qubit vectors
d7=lambda y: sum(((y>>D[i])&1)<<i for i in range(7))
plaq7=[sum(1<<D.index(q) for q in p) for p in plaq]
CX=set([0])
for g in plaq7: CX|=set(c^g for c in CX)
cs0=np.array([1. if x in CX else 0 for x in range(128)],complex); cs1=np.array([1. if (x^127) in CX else 0 for x in range(128)],complex)
def emb(u):
    v=np.zeros(N,complex); dd=np.array([d7(y) for y in idx])
    flagzero=((idx>>4)&1)==0 & True
    fz=(((idx>>4)&1)==0)&(((idx>>9)&1)==0)
    v[fz]=u[dd[fz]]; return v
# check operator H = L^dag X^D L ; magic = +1 eigvec of H within code
def Hop(v):
    v=tl(v,False)
    for q in D: v=X(v,q)
    return tl(v,True)
B=[emb(cs0),emb(cs1)]
M=np.array([[np.vdot(B[i],Hop(B[j]))/np.vdot(B[i],B[i]) for j in range(2)] for i in range(2)])
ev,evec=np.linalg.eig(M)
k=np.argmin(abs(ev-1)); m=evec[0,k]*B[0]+evec[1,k]*B[1]; mperp=evec[0,1-k]*B[0]+evec[1,1-k]*B[1]
print('eigs',ev)
def run(fl):
    v=m.copy()
    v=tl(v,True)  # first layer applies L^dag? circuit: layer e = L (T on Tset, Tdag others) applied to input
    # NOTE: circuit applies L first; check H must be L^dag X L ... we apply L:
    v=m.copy(); v=tl(v,False)
    for q in PART: pass
    # partners |+>: emb set them 0 only; make partner superposition by summing X images
    for q in PART: v=(v+X(v,q))
    def ins(st):
        nonlocal v
        for (s,x,z) in fl:
            if s==st:
                for q in range(15):
                    if z>>q&1: v=Z(v,q)
                    if x>>q&1: v=X(v,q)
    ins(0)
    for st,(name,ops) in enumerate(L):
        if name=='cx':
            for c,t in ops: v=cx(v,c,t)
        else:
            q=ops[0]; v=0.5*(v+X(v,q))
        ins(st+1)
    # flags measured Z postselect 0; partners X postselect +
    v=v*((((idx>>4)&1)==0)&(((idx>>9)&1)==0))
    for q in PART: v=0.5*(v+X(v,q))
    v=tl(v,True)
    # project partners to |0> components only (they're |+>): take amplitude at partner bits 0 times norm
    keep=np.zeros(N,bool)
    keep[[y for y in range(N) if all(((y>>q)&1)==0 for q in PART+FL)]]=True
    return v*keep
def wrongamp(out):
    mp=mperp/np.linalg.norm(mperp); mm=m/np.linalg.norm(m)
    return abs(np.vdot(mp,out)), abs(np.vdot(mm,out))
print('ideal',wrongamp(run([])))
cnt=0; mx=0
for i in range(len(fr)):
    s1,a1,b1=fr[i]
    for j in range(i):
        s2,a2,b2=fr[j]
        if s1^s2==0 and not passes(0,a1^a2,b1^b2):
            r=wrongamp(run([faults[i],faults[j]]))[0]; mx=max(mx,r); cnt+=1
print('checked',cnt,'max wrong among support-failing pairs',mx)
import random
random.seed(1)
surv=[i for i,(s,a,b) in enumerate(fr) if s==0]
best=0
for _ in range(400):
    i,j,k=random.sample(surv,3)
    if fr[i][0]^fr[j][0]^fr[k][0]: continue
    r=wrongamp(run([faults[i],faults[j],faults[k]]))[0]; best=max(best,r)
print('max wrong over random triples',best)
