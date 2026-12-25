import sys,time
src=open('adv.py').read().split("cases={")[0]
exec(src)
# planar pieces O_p^c for p < n : e2 pattern = tr(omega^c U^(2^p-1)) in A,B
def Tpoly_p(c,p):
    N=2**p-1
    return [(N-k,k) for k in range(N+1) if (c+k)%3!=0]
PL=[]
p=1
while 2**p < L:
    for c in range(3):
        pat=ab_to_pattern(Tpoly_p(c,p))
        if pat: PL.append(planar_op(pat))
    p+=1
def shiftop(v,dx,dy,dz):
    out=0
    while v:
        b=v&-v; i=b.bit_length()-1; v^=b
        a=i%2; s_=i//2; x=s_//(L*L); y=(s_//L)%L; z=s_%L
        out|=1<<qidx(a,x+dx,y+dy,z+dz)
    return out
def test3(op,wc=3):
    ok,ns,nd=test2(op)
    if ok: return ok,ns,nd,0
    S=syn(op); outside=((1<<L**3)-1)&~S
    # rebuild basis (test2 internal); simpler: recompute and extend
    basis={}
    for s_ in KER.values(): add(basis,s_)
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
    nplan=0
    for base in PL:
        for dx in range(L):
          for dy in range(L):
            for dz in range(L):
              f=shiftop(base,dx,dy,dz)
              fs=syn(f)&outside
              if fs==0:
                  if add(basis,f): nplan+=1
                  continue
              # dress: local qubits around each excited check outside S
              qs=set()
              v=fs
              while v:
                  b=v&-v; ci=b.bit_length()-1; v^=b
                  cx=ci//(L*L); cy=(ci//L)%L; cz=ci%L
                  for i in range(-1,2):
                    for j in range(-1,2):
                      for k in range(-1,2):
                        for a in (0,1): qs.add(qidx(a,cx+i,cy+j,cz+k))
              if len(qs)>400: continue
              piv={}
              for q in qs:
                  sp=qsyn[q]&outside; oc=1<<q
                  while sp:
                      pp=sp.bit_length()-1
                      if pp in piv: sp^=piv[pp][0]; oc^=piv[pp][1]
                      else: break
                  if sp: piv[sp.bit_length()-1]=(sp,oc)
              sp=fs; oc=f
              while sp:
                  pp=sp.bit_length()-1
                  if pp in piv: sp^=piv[pp][0]; oc^=piv[pp][1]
                  else: break
              if sp==0 and add(basis,oc): nplan+=1
    return reduce(basis,op)==0, ns, nd, nplan
cases={
 "half planar T0 (y<8)": restrict(T0,lambda x,y,z: y<8),
 "half planar T0 (y+z<12)": restrict(T0,lambda x,y,z: (y+z)<12),
}
for name,op in cases.items():
    t=time.time(); r=test3(op)
    print(f"{name}: {r} ({time.time()-t:.0f}s)",flush=True)
