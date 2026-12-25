import sys,itertools
src=open('span2.py').read().split("rng=random.Random(1)")[0]
exec(src)
def popc(v): return bin(v).count('1')
def greedy_cost(op,outside):
    qs=[i for i in range(NQ) if op>>i&1]
    best=10**9
    # try greedy from each start
    for start in qs[:8]:
        cur=0; rem=set(qs); order=[start]; rem.remove(start); s=qsyn[start]; mx=popc(s&outside)
        while rem:
            q=min(rem,key=lambda q: popc((s^qsyn[q])&outside))
            s^=qsyn[q]; rem.remove(q); mx=max(mx,popc(s&outside))
        best=min(best,mx)
    return best
stabcost=max(greedy_cost(s,(1<<L**3)-1) for s in stabs[:5])
print("stabilizer generator path cost (all excitations counted):",stabcost)
for R in [2,3,4,6,8]:
    op=0
    for x in range(R):
      for y in range(R):
        for z in range(R): op|=1<<qidx(0,x,y,z)
    S=syn(op); outside=((1<<L**3)-1)&~S
    basis={}
    for s in stabs: add(basis,s)
    mxc=0; used=0
    for x0 in range(-1,R+1):
      for y0 in range(-1,R+1):
        for z0 in range(-1,R+1):
          qs=[qidx(a,x0+i,y0+j,z0+k) for i in range(w) for j in range(w) for k in range(w) for a in (0,1)]
          piv={}
          for q in qs:
              sp=qsyn[q]&outside; oc=1<<q
              while sp:
                  pp=sp.bit_length()-1
                  if pp in piv: sp^=piv[pp][0]; oc^=piv[pp][1]
                  else: break
              if sp: piv[sp.bit_length()-1]=(sp,oc)
              else:
                  if add(basis,oc):
                      used+=1; mxc=max(mxc,greedy_cost(oc,outside))
    print(f"R={R}: in span {reduce(basis,op)==0}; pieces {used}; max piece path cost {mxc}; so eps(X_B) <= {max(mxc,stabcost)}",flush=True)
