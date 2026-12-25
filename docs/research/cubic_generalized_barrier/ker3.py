import sys
src=open('span2.py').read().split("rng=random.Random(1)")[0]
exec(src)
def fr(a,n):
    M=F if a==0 else G
    cur={(0,0,0):1}
    for _ in range(n):
        nxt={}
        for (u,v,w_),c in cur.items():
            for m in M:
                k=((u-m[0])%L,(v-m[1])%L,(w_-m[2])%L); nxt[k]=nxt.get(k,0)^1
        cur={k:1 for k,c in nxt.items() if c}
    return list(cur)
b={}
for s in stabs: add(b,s)
for a in (0,1):
    offs=fr(a,L-1)
    for x in range(L):
      for y in range(L):
        for z in range(L):
          op=0
          for (u,v,w_) in offs: op^=1<<qidx(a,x+u,y+v,z+w_)
          add(b,op)
base=len(b)
print("stabs+fractal families rank",base,"kernel",len(KER))
def plane(a,axis,c):
    op=0
    for x in range(L):
      for y in range(L):
        for z in range(L):
          if (x,y,z)[axis]==c: op|=1<<qidx(a,x,y,z)
    return op
for a in (0,1):
  for axis in range(3):
    p=plane(a,axis,0)
    print(f"plane qubit{a+1} axis{axis}: syndrome zero {syn(p)==0}; in stab span {reduce({k:v for k,v in [(s.bit_length()-1,s) for s in []]},p)==0 if False else ''} in stabs+fractals span: {reduce(b,p)==0}")
# add all zero-syndrome planes and lines, see rank
for a in (0,1):
  for axis in range(3):
    for c in range(L):
      p=plane(a,axis,c)
      if syn(p)==0: add(b,p)
print("after adding zero-syndrome planes:",len(b))
