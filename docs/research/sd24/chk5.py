import random
def red(a):
    for d in range(7,3,-1):
        if a>>d&1: a^=0x1F<<(d-4)
    return a
def mul(a,b):
    r=0
    for i in range(4):
        if b>>i&1: r^=a<<i
    return red(r)
def cyc(a):
    while a>>5: a=(a&0x1F)^(a>>5)
    return a
def conj(t): t2=mul(t,t); return mul(t2,t2)
def lift(t):
    r=0
    for i in range(4):
        if t>>i&1: r^=cyc(0x1E<<i)
    return cyc(r)
F4=[t for t in range(16) if conj(t)==t]
rnd=random.Random(2)
for trial in range(5):
    A=[[0]*4 for _ in range(4)]
    for i in range(4):
        A[i][i]=rnd.choice(F4)
        for j in range(i+1,4): A[i][j]=rnd.randrange(16); A[j][i]=conj(A[i][j])
    vecs=[]
    for i in range(4):
        for t in (1,2,4,8):
            a=[0]*4;a[i]=t
            z=[0]*4
            for j in range(4):
                for k in range(4):
                    if a[k]: z[j]^=mul(a[k],A[k][j])
            x=sum(lift(a[j])<<(5*j) for j in range(4)); zz=sum(lift(z[j])<<(5*j) for j in range(4))
            vecs.append((x,zz))
    bad=sum((bin(u[0]&v[1]).count('1')+bin(u[1]&v[0]).count('1'))%2 for u in vecs for v in vecs)
    print('nonorth',bad)
