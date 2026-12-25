import sys,random,time
src=open('span6.py').read().split("rng=random.Random(11)")[0]
exec(src)
rng=random.Random(5)
def mk(pred,types):
    op=0
    for x in range(L):
      for y in range(L):
        for z in range(L):
          if pred(x,y,z):
            for a in types: op|=1<<qidx(a,x,y,z)
    return op
cases={
 "slab q1 z<8": mk(lambda x,y,z: z<8,(0,)),
 "slab both z<8": mk(lambda x,y,z: z<8,(0,1)),
 "plane q1 z=0": mk(lambda x,y,z: z==0,(0,)),
 "plane q2 z=0": mk(lambda x,y,z: z==0,(1,)),
 "diag plane q1 x+y+z=0 mod16": mk(lambda x,y,z:(x+y+z)%L==0,(0,)),
 "box both R=8": mk(lambda x,y,z: x<8 and y<8 and z<8,(0,1)),
 "ball q1 r<6": mk(lambda x,y,z: (min(x,L-x)**2+min(y,L-y)**2+min(z,L-z)**2)<36,(0,)),
 "random plane d=.3": mk(lambda x,y,z: z==0 and rng.random()<0.3,(0,1)),
 "random slab d=.3": mk(lambda x,y,z: z<4 and rng.random()<0.3,(0,1)),
}
for name,op in cases.items():
    t=time.time(); r=test2(op)
    print(f"{name}: {r} ({time.time()-t:.0f}s)",flush=True)
