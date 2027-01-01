import os  # read sibling scripts from this folder
if "__file__" in globals(): os.chdir(os.path.dirname(os.path.abspath(__file__)))
# Octagon code k; cat congruent to data; which cat patterns P give an error that is not a scalar
# on the magic state? E_P = 2^{-|P|/2} X_P sum_{B subset P} i^{|B|} (-1)^{|B cap D|} Z_B.
import itertools, sys, numpy as np
k=int(sys.argv[1]); d=2*k+1
sq=[(a,b) for a in range(2*k) for b in range(k) if b<a and a+b<2*k]
octs=[(a,b) for a in range(2*k+1) for b in range(k) if b<a and a+b<=2*k]
Q=[('b',i) for i in range(2*k+1)]+[('s',p,m,n) for p in sq for m in (0,1) for n in (0,1)]
idx={q:j for j,q in enumerate(Q)}; n=len(Q)
def diag(p,m): return (p[0]+1,p[1]+1) if m else p
def anti(p,nn): return (p[0],p[1]+1) if nn else (p[0]+1,p[1])
rows=[]
for p in sq: rows.append([1 if q[0]=='s' and q[1]==p else 0 for q in Q])
for v in octs:
    r=[]
    for q in Q:
        if q[0]=='b': i=q[1]; r.append(((v==(i,0))+(v==(i+1,0)))%2)
        else: _,p,m,nn=q; r.append(((v==diag(p,m))+(v==anti(p,nn)))%2)
    rows.append(r)
H=np.array(rows,dtype=np.uint8)%2
def rref(M):
    M=M.copy()%2; piv=[]; r=0
    for c in range(M.shape[1]):
        pr=[i for i in range(r,M.shape[0]) if M[i,c]]
        if not pr: continue
        M[[r,pr[0]]]=M[[pr[0],r]]
        for i in range(M.shape[0]):
            if i!=r and M[i,c]: M[i]^=M[r]
        piv.append(c); r+=1
        if r==M.shape[0]: break
    return M[:r],piv
Hr,piv=rref(H); rank=len(piv)
assert n-2*rank==1, (n,rank)
def in_row(x):
    # x in rowspace of H?
    y=x.copy()
    for i,c in enumerate(piv):
        if y[c]: y^=Hr[i]
    return not y.any()
# pattern D: H 1_D = b, b_f = 1 iff |f| = 2 mod 4
b=np.array([(int(r.sum())//2)%2 for r in H],dtype=np.uint8)
A=np.concatenate([H,b[:,None]],axis=1); Ar,pv=rref(A); assert n not in pv
Dv=np.zeros(n,dtype=np.uint8)
for i,c in enumerate(pv): Dv[c]=Ar[i,n]
for r,bb in zip(H,b): assert (int(r.sum())+2*int((r&Dv).sum()))%4==0
def kernel_in(P):
    # basis of {x : supp x subset P, H x = 0}
    cols=[j for j in range(n) if P[j]]
    M=H[:,cols]; Mr,pv=rref(M)
    free=[c for c in range(len(cols)) if c not in pv]
    basis=[]
    for f in free:
        x=np.zeros(len(cols),dtype=np.uint8); x[f]=1
        for i,c in enumerate(pv):
            if Mr[i,f]: x[c]=1
        full=np.zeros(n,dtype=np.uint8); full[cols]=x; basis.append(full)
    return basis
def c1(P):
    basis=kernel_in(P); tot=0j
    if len(basis)>22: return None
    for coeffs in itertools.product((0,1),repeat=len(basis)):
        x=np.zeros(n,dtype=np.uint8)
        for c,v in zip(coeffs,basis):
            if c: x^=v
        if not in_row(x):
            w=int(x.sum()); tot+=(1j)**w*(-1)**int((x&Dv).sum())
    return tot
def harmful(P):
    P=np.array(P,dtype=np.uint8)
    if H.dot(P).astype(int).sum()%1: pass
    if (H.dot(P)%2).any(): return False      # detected
    if not in_row(P): P=1-P
    v=c1(P)
    return None if v is None else abs(v)>1e-9
# positions (scale 8) for the congruent cat
def pos(q):
    if q[0]=='b': return (8*q[1]+5,0)
    _,p,m,nn=q
    return (8*p[0]+(5 if m and nn else 7 if m else 1 if nn else 3), 8*p[1]+(8 if m and nn else 4 if (m or nn) else 0))
P_=[pos(q) for q in Q]
E=[]
for a in range(n):
    for c in range(a+1,n):
        (x1,y1),(x2,y2)=P_[a],P_[c]
        if (y1==y2 and abs(x1-x2)<=4) or (abs(y1-y2)==4 and abs(x1-x2)<=2): E.append((a,c))
def bd(P): return sum(P[a]!=P[c] for a,c in E)
# families: unions of squares
best=None; cnt=0
S=len(sq)
lim=min(S,16)
for mask in range(1,1<<lim):
    P=[0]*n
    for t in range(lim):
        if mask>>t&1:
            for m in (0,1):
                for nn in (0,1): P[idx[('s',sq[t],m,nn)]]=1
    h=harmful(P); cnt+=1
    if h:
        bb=bd(P)
        if best is None or bb<best[0]: best=(bb,[sq[t] for t in range(lim) if mask>>t&1])
print("k",k,"d",d,"n",n,"edges",len(E),"squares",S,"min boundary harmful square-union",best)
