import numpy as np, itertools, sys
F=[(0,0,0),(1,0,0),(0,1,0),(0,0,1)]
G=[(0,0,0),(1,1,0),(0,1,1),(1,0,1)]
L=int(sys.argv[1]); w=int(sys.argv[2]); Rs=[int(x) for x in sys.argv[3].split(',')]; kind=sys.argv[4] if len(sys.argv)>4 else 'q1'
def site(x,y,z): return ((x%L)*L+(y%L))*L+(z%L)
def qidx(a,x,y,z): return 2*site(x,y,z)+a
NQ=2*L**3
# syndrome of flipping qubit (a,r): checks c = r - m
qsyn=[0]*NQ
for x in range(L):
  for y in range(L):
    for z in range(L):
      for a,M in ((0,F),(1,G)):
        v=0
        for m in M: v^=1<<site(x-m[0],y-m[1],z-m[2])
        qsyn[qidx(a,x,y,z)]=v
def syn(op):
    v=0; q=op
    while q:
        b=q&-q; i=b.bit_length()-1; v^=qsyn[i]; q^=b
    return v
# X stabilizer generators (commute with Z checks): for Haah code, X-cube at c: qubit-1 at c - m for m in G (barred), qubit-2 at c - m for m in F
stabs=[]
for x in range(L):
  for y in range(L):
    for z in range(L):
      v=0
      for m in G: v^=1<<qidx(0,x-m[0],y-m[1],z-m[2])
      for m in F: v^=1<<qidx(1,x-m[0],y-m[1],z-m[2])
      stabs.append(v)
assert all(syn(s)==0 for s in stabs[:20]), "stabilizer check failed"
def reduce(basis,v):
    # basis: dict pivot->vector
    while v:
        p=v.bit_length()-1
        if p in basis: v^=basis[p]
        else: return v
    return 0
def add(basis,v):
    v=reduce(basis,v)
    if v: basis[v.bit_length()-1]=v; return True
    return False
for R in Rs:
    op=0
    for x in range(R):
      for y in range(R):
        for z in range(R):
          if kind in('q1','both'): op|=1<<qidx(0,x,y,z)
          if kind in('q2','both'): op|=1<<qidx(1,x,y,z)
    S=syn(op); outside=((1<<L**3)-1)&~S
    basis={}
    for s in stabs: add(basis,s)
    # window ops with syndrome inside S
    nwin=0
    for x0 in range(L):
      for y0 in range(L):
        for z0 in range(L):
          qs=[qidx(a,x0+i,y0+j,z0+k) for i in range(w) for j in range(w) for k in range(w) for a in (0,1)]
          # solve: combos c of qs with syn(c)&outside==0 : kernel of matrix (qsyn[q]&outside)
          # gaussian elimination tracking combinations
          rows=[]  # (synpart, opcombo)
          piv={}
          for q in qs:
              sp=qsyn[q]&outside; oc=1<<q
              while sp:
                  p=sp.bit_length()-1
                  if p in piv: sp^=piv[p][0]; oc^=piv[p][1]
                  else: break
              if sp: piv[sp.bit_length()-1]=(sp,oc)
              else:
                  if add(basis,oc): nwin+=1
    inspan = reduce(basis,op)==0
    print(f"L={L} w={w} R={R} kind={kind} |S|={bin(S).count('1')} window-gens added={nwin} rank={len(basis)} X_B in span: {inspan}",flush=True)
