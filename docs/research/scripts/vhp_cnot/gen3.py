import pickle, itertools
data,Rk,Sk,den,Gxz,lowP,lowQ=pickle.load(open('leandata.pkl','rb'))
B2=list(itertools.product([0,1],repeat=2)); idx2={b:i for i,b in enumerate(B2)}
CUT={0:((0,2),(1,3)),1:((0,3),(1,2)),2:((0,1),(2,3))}
def side(q,t): return (t[q[0]],t[q[1]])
def pv(x,z,a):
    out=[0]*4
    for y in B2:
        yx=tuple((y[k]+x[k])%2 for k in range(2)); out[idx2[y]]=(-1)**((z[0]*yx[0]+z[1]*yx[1])%2)*a[idx2[yx]]
    return out
D={0:0,1:1,-1:2,1j:3,-1j:4}
def code(v):
    n=0
    for i,z in enumerate(v):
        z=complex(z); key=complex(round(z.real),round(z.imag))
        n+=D[key if key.imag!=0 else key.real]*5**i
    return n
A=[];Bv=[]
for (c,a,b,N) in data:
    X,Y=CUT[c]
    A.append([code(pv(side(X,xs),side(X,zs),a)) for xs,zs in Gxz]); Bv.append([code(pv(side(Y,xs),side(Y,zs),b)) for xs,zs in Gxz])
def tab(name,T):
    return f"def {name} : Fin 10 → Fin 16 → ℕ := ![\n" + ",\n".join("  ![" + ", ".join(map(str,r)) + "]" for r in T) + "]\n"
open('data3.lean','w').write(tab("tabAn",A)+"\n"+tab("tabBn",Bv))
print(max(len(l) for l in open('data3.lean').read().split('\n')))
