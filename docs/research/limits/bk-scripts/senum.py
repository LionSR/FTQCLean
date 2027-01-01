# Signed weight enumerators of [[n,1]] stabilizer codes for T-axis inputs rho = (I + r (X+Y+Z)/sqrt3)/2.
# Pauli = (x, z, p): i^p X^x Z^z, x,z bitmasks (X before Z on each qubit).
import numpy as np, random, math
def mul(a,b):
    x1,z1,p1=a; x2,z2,p2=b
    return (x1^x2, z1^z2, (p1+p2+2*bin(z1&x2).count('1'))%4)
def herm_sign(a):
    x,z,p=a; e=(p-bin(x&z).count('1'))%4
    assert e%2==0, a
    return 1 if e==0 else -1
def wt(a): return bin(a[0]|a[1]).count('1')
def parse(s):
    x=z=0; p=0
    for j,c in enumerate(s):
        if c in 'XY': x|=1<<j
        if c in 'ZY': z|=1<<j
        if c=='Y': p+=1   # Y = i X Z
    return (x,z,p%4)
def fwht(a):
    a=a.copy(); h=1
    while h<len(a):
        for i in range(0,len(a),2*h):
            u=a[i:i+h].copy(); v=a[i+h:i+2*h].copy(); a[i:i+h]=u+v; a[i+h:i+2*h]=u-v
        h*=2
    return a
class Code:
    def __init__(self,gens,lx,lz,n):
        self.n=n; m=len(gens); self.m=m
        Ly=mul((0,0,1),mul(lx,lz))     # Ybar = i Xbar Zbar
        self.L=[(0,0,0),lx,Ly,lz]
        self.sign=np.zeros((4,2**m)); self.w=np.zeros((4,2**m),dtype=int)
        for a in range(2**m):
            g=(0,0,0)
            for i in range(m):
                if a>>i&1: g=mul(g,gens[i])
            for li,L in enumerate(self.L):
                h=mul(g,L); self.sign[li,a]=herm_sign(h); self.w[li,a]=wt(h)
    def outputs(self,r):
        t=r/math.sqrt(3)
        c=np.array([fwht(self.sign[l]*t**self.w[l]) for l in range(4)])  # c[l, syndrome]
        v=c[1:]/c[0]; prob=c[0]   # prob up to 2^-n factors
        return v,prob
    def best(self,r):
        v,prob=self.outputs(r); a=np.abs(v)
        rT=a.sum(0)/math.sqrt(3); rH=np.max(np.stack([a[0]+a[1],a[0]+a[2],a[1]+a[2]]),0)
        return rT.max(), rH.max()
if __name__=="__main__":
    five=[parse(s) for s in ["XZZXI","IXZZX","XIXZZ","ZXIXZ"]]
    C=Code(five,parse("XXXXX"),parse("ZZZZZ"),5)
    for r in [0.6,0.65,math.sqrt(3/7),0.66,0.7,0.9]:
        print(round(r,4), C.best(r))
