import numpy as np, sys, random
exec(open('span.py').read().split("for R in Rs:")[0].replace("L=int(sys.argv[1]); w=int(sys.argv[2]); Rs=[int(x) for x in sys.argv[3].split(',')]; kind=sys.argv[4] if len(sys.argv)>4 else 'q1'","L=int(sys.argv[1]); w=int(sys.argv[2])"))
# kernel of syn (stabs + logicals)
def kernel_basis():
    piv={}; ker={}
    for q in range(NQ):
        sp=qsyn[q]; oc=1<<q
        while sp:
            p=sp.bit_length()-1
            if p in piv: sp^=piv[p][0]; oc^=piv[p][1]
            else: break
        if sp: piv[sp.bit_length()-1]=(sp,oc)
        else: add(ker,oc)
    return ker
KER=kernel_basis()
print("kernel dim",len(KER),"stab rank", end=' ')
sb={}
for s in stabs: add(sb,s)
print(len(sb),"=> k =",len(KER)-len(sb))
def poly_pow_op(a,p):
    # qubit-a fractal: e = (Mbar)^(2^p-1) where M=F or G ; syndrome = corners
    M=F if a==0 else G
    # polynomial as set of offsets (mod 2), compute power by repeated multiplication of barred monomials
    cur={(0,0,0):1}
    for _ in range(2**p-1):
        nxt={}
        for (u,v,w_),c in cur.items():
            for m in M:
                k=((u-m[0])%L,(v-m[1])%L,(w_-m[2])%L)
                nxt[k]=nxt.get(k,0)^1
        cur={k:1 for k,c in nxt.items() if c}
    return list(cur.keys())
FRAC={}
p=1
while 2**p<=L//2:
    for a in (0,1): FRAC[(a,p)]=poly_pow_op(a,p)
    p+=1
def frac_ops(S):
    out=[]
    for (a,p),offs in FRAC.items():
        for x in range(L):
          for y in range(L):
            for z in range(L):
              op=0
              for (u,v,w_) in offs: op^=1<<qidx(a,x+u,y+v,z+w_)
              if syn(op)&~S==0: out.append(op)
    return out
def test(op,usefrac=True,useker=True):
    S=syn(op); outside=((1<<L**3)-1)&~S
    basis={}
    for s in (KER.values() if useker else stabs): add(basis,s)
    nfr=0
    if usefrac:
        for f in frac_ops(S):
            if add(basis,f): nfr+=1
    for x0 in range(L):
      for y0 in range(L):
        for z0 in range(L):
          qs=[qidx(a,x0+i,y0+j,z0+k) for i in range(w) for j in range(w) for k in range(w) for a in (0,1)]
          piv={}
          for q in qs:
              sp=qsyn[q]&outside; oc=1<<q
              while sp:
                  pp=sp.bit_length()-1
                  if pp in piv: sp^=piv[pp][0]; oc^=piv[pp][1]
                  else: break
              if sp: piv[sp.bit_length()-1]=(sp,oc)
              else: add(basis,oc)
    return reduce(basis,op)==0, bin(S).count('1'), nfr
rng=random.Random(1)
for dens in [0.002,0.01,0.05,0.2,0.5]:
    res=[]
    for trial in range(4):
        op=0
        for q in range(NQ):
            if rng.random()<dens: op|=1<<q
        ok,s,nfr=test(op)
        ok2,_,_=test(op,usefrac=False)
        res.append((ok,ok2,s,nfr))
    print("density",dens,res,flush=True)
