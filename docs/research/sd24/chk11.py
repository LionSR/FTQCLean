import random
PHI=0x7FF
def red(a):
    for d in range(20,9,-1):
        if a>>d&1: a^=PHI<<(d-10)
    return a
def mul(a,b):
    r=0
    for i in range(10):
        if b>>i&1: r^=a<<i
    return red(r)
def cyc(a):
    while a>>11: a=(a&0x7FF)^(a>>11)
    return a
def conj(t):
    r=0
    for i in range(10):
        if t>>i&1: r^=1<<((11-i)%11)
    r=cyc(r)
    if r>>10&1: r^=0x7FF
    return r&0x3FF
def lift(t):
    r=0
    for i in range(10):
        if t>>i&1: r^=cyc(0x7FE<<i)
    return cyc(r)
sub=[t for t in range(1024) if conj(t)==t]
rnd=random.Random(5)
for trial in range(5):
    al=rnd.choice(sub);ga=rnd.choice(sub);be=rnd.randrange(1024);bb=conj(be)
    vecs=[]
    for a1,a2 in [(1<<i,0) for i in range(10)]+[(0,1<<i) for i in range(10)]:
        z1=mul(a1,al)^mul(a2,bb); z2=mul(a1,be)^mul(a2,ga)
        x=lift(a1)|(lift(a2)<<11); z=lift(z1)|(lift(z2)<<11)
        vecs.append((x,z))
    bad=sum((bin(u[0]&v[1]).count('1')+bin(u[1]&v[0]).count('1'))%2 for u in vecs for v in vecs)
    # rank
    b={}
    for x,z in vecs:
        w=x|(z<<22)
        for p in sorted(b,reverse=True):
            if w>>p&1: w^=b[p]
        if w: b[w.bit_length()-1]=w
    print('nonorth pairs',bad,'rank',len(b))
