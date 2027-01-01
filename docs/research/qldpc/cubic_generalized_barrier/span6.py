import sys,random,time
src=open('span2.py').read().split("rng=random.Random(1)")[0]
exec(src)
def test2(op,wc=3):
    S=syn(op); outside=((1<<L**3)-1)&~S
    basis={}
    for s in KER.values(): add(basis,s)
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
    nd=0
    for (a,p),offs in FRAC.items():
        M=F if a==0 else G; sc=2**p
        for x in range(L):
          for y in range(L):
            for z in range(L):
              fop=0
              for (u,v,w_) in offs: fop^=1<<qidx(a,x+u,y+v,z+w_)
              fs=syn(fop)&outside
              if fs==0:
                  if add(basis,fop): nd+=1
                  continue
              # corners in check coords: (x,y,z) - sc*m ; local qubits near each corner
              qs=set()
              for m in M:
                  cx,cy,cz=x-sc*m[0],y-sc*m[1],z-sc*m[2]
                  for i in range(-1,wc-1):
                    for j in range(-1,wc-1):
                      for k in range(-1,wc-1):
                        for b in (0,1): qs.add(qidx(b,cx+i,cy+j,cz+k))
              piv={}
              for q in qs:
                  sp=qsyn[q]&outside; oc=1<<q
                  while sp:
                      pp=sp.bit_length()-1
                      if pp in piv: sp^=piv[pp][0]; oc^=piv[pp][1]
                      else: break
                  if sp: piv[sp.bit_length()-1]=(sp,oc)
              sp=fs; oc=fop
              while sp:
                  pp=sp.bit_length()-1
                  if pp in piv: sp^=piv[pp][0]; oc^=piv[pp][1]
                  else: break
              if sp==0:
                  if add(basis,oc): nd+=1
    return reduce(basis,op)==0, bin(S).count('1'), nd
rng=random.Random(11)
keys=list(FRAC.keys())
for trial in range(6):
    op=0
    nf=rng.randint(1,4)
    for _ in range(nf):
        a,p=rng.choice(keys)
        x,y,z=rng.randrange(L),rng.randrange(L),rng.randrange(L)
        for (u,v,w_) in FRAC[(a,p)]: op^=1<<qidx(a,x+u,y+v,z+w_)
    for q in range(NQ):
        if rng.random()<0.01: op^=1<<q
    t=time.time(); r=test2(op)
    print(f"trial {trial}: {nf} fractals + 1% noise: dressed-fractal span {r}  ({time.time()-t:.0f}s)",flush=True)
