import numpy as np
rng=np.random.default_rng(1)
def run(m=6,M=400,eps=0.08,epsp=0.08,trials=20):
    worst=0;worst_split=0
    for _ in range(trials):
        Ts=[]
        for r in range(M):
            T=np.zeros((m,m),complex)
            al=(1-eps)*np.exp(1j*rng.uniform(0,2*np.pi))
            T[0,0]=al
            a=rng.normal(size=m-1)+1j*rng.normal(size=m-1); a*=eps/np.linalg.norm(a)
            b=rng.normal(size=m-1)+1j*rng.normal(size=m-1); b*=eps/np.linalg.norm(b)
            J=rng.normal(size=(m-1,m-1))+1j*rng.normal(size=(m-1,m-1)); J*=epsp/np.linalg.norm(J,2)
            T[0,1:]=a;T[1:,0]=b;T[1:,1:]=J
            Ts.append(T)
        e0=np.zeros(m,complex);e0[0]=1
        def prod(i,j,x):
            for T in Ts[i:j]: x=T@x
            return x
        g=np.linalg.norm(prod(0,M,e0))
        # any z entering at round r: growth relative to full good growth / growth up to r
        for r in [1,M//3,M//2,M-5]:
            gr=np.linalg.norm(prod(0,r,e0))
            for __ in range(5):
                z=rng.normal(size=m)+1j*rng.normal(size=m); z/=np.linalg.norm(z)
                ratio=np.linalg.norm(prod(r,M,z))*gr/g
                worst=max(worst,ratio)
    return worst
for eps in [0.02,0.05,0.1,0.2]:
    print(eps, run(eps=eps,epsp=eps), "  growth(full) ~", (1-eps)**400)
print("persistent junk (J norm 1, like a bath with memory):")
for eps in [0.05,0.1]:
    print(eps, run(eps=eps,epsp=1.0))
# persistent junk J = I (a junk register never detected, as a bath with memory)
_src = open(__file__).read().split('for eps in')[0].replace(
    "J*=epsp/np.linalg.norm(J,2)", "J=epsp*np.eye(m-1)")
exec(_src)
for eps in [0.05, 0.1]:
    print(eps, "J=I:", run(eps=eps, epsp=1.0))
