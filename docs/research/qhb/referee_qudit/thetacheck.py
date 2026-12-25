import sys, importlib.util
from fractions import Fraction as Fr
sys.argv=['x','24','40','60','10']
src=open('/home/user/FTQCLean/docs/research/qhb/qudit_uniform_sharp.py').read().split("\n# regions")[0]
from truth import polymul, polypow
worst=9; viol=0
for c in (24,35,48):
    g={}; exec(src.replace("c = int(sys.argv[1])","c = %d"%c).split("Regions as in")[0] if False else src.replace("c = int(sys.argv[1]); T = int(sys.argv[2]); S2 = int(sys.argv[3]); NI = int(sys.argv[4])","c=%d; T=40; S2=60; NI=10"%c), g)
    th=g['theta_split']
    for t in range(2,26):
        for n in (4*t+1,4*t+3,5*t):
            for s in range(1,2*t):
                m=n-s-1; M=2*t-s
                G=polymul(polypow([1,0,c],m,M),polypow([2,c-1],s,M))[:M+1]; G+=[0]*(M+1-len(G))
                if G[M]==0: continue
                true=Fr(G[M-1] if M>=1 else 0, G[M])
                bnd=th(s, None, (t,n))
                if bnd<true: viol+=1
                worst=min(worst, float(bnd/true) if true else 9)
print("theta_split(exact per source) >= true N(M-1)/N(M): violations",viol,"; min ratio bound/true",worst)
