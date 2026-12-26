import numpy as np, itertools, sympy as sp, pickle
exec(open('ub3.py').read().split("atoms=[];labs=[]")[0])
G,sup,sol=pickle.load(open('tw.pkl','rb'))
s6=sp.sqrt(6)
def gi(z): return (int(round(z.real)),int(round(z.imag)))
base=[]
for (cut,i,j),w in zip(sup,sol):
    w=sp.nsimplify(w); r=w.subs(s6,0); s=sp.simplify((w-r)/s6)
    base.append((cut,[gi(z) for z in st[i]],[gi(z) for z in st[j]],sp.Rational(r),sp.Rational(s)))
for b in base: print(b)
Gxz=[(g[0],g[1]) for g in G]; print(Gxz)
# exact check of J_{p*} = sum_k w_k/16 sum_g prod(g a, g b)
def pv(xz,a):  # (X^x Z^z a)(y) = (-1)^{z.(y+x)} a(y+x), 2-qubit
    x,z=xz; out=[0]*4
    for y in B2:
        yx=tuple((y[k]+x[k])%2 for k in range(2)); out[idx2[y]]=(-1)**(z[0]*yx[0]+z[1]*yx[1])*a[idx2[yx]]
    return out
CUTS2={'sep':((0,2),(1,3)),'swap':((0,3),(1,2)),'EB':((0,1),(2,3))}
def prodE(cut,a,b):
    X,Y=CUTS2[cut]; a=[sp.Integer(u)+sp.I*v for u,v in a]; b=[sp.Integer(u)+sp.I*v for u,v in b]
    na=sum(abs(z)**2 for z in a); nb=sum(abs(z)**2 for z in b)
    return sp.Matrix(16,16,lambda I_,J_: a[idx2[(B[I_][X[0]],B[I_][X[1]])]]*sp.conjugate(a[idx2[(B[J_][X[0]],B[J_][X[1]])]])*b[idx2[(B[I_][Y[0]],B[I_][Y[1]])]]*sp.conjugate(b[idx2[(B[J_][Y[0]],B[J_][Y[1]])]])/(na*nb))
tot=sp.zeros(16,16)
for cut,a,b,r,s in base:
    X,Y=CUTS2[cut]
    ac=[complex(u,v) for u,v in a]; bc=[complex(u,v) for u,v in b]
    for (xs,zs) in Gxz:
        a2=pv(((xs[X[0]],xs[X[1]]),(zs[X[0]],zs[X[1]])),ac); b2=pv(((xs[Y[0]],xs[Y[1]]),(zs[Y[0]],zs[Y[1]])),bc)
        tot+= (r+s*s6)/16*prodE(cut,[gi(z) for z in a2],[gi(z) for z in b2])
p=(8-2*s6)/5
Ae=sp.Matrix(A).applyfunc(sp.nsimplify); D2e=sp.Matrix(D2A).applyfunc(sp.nsimplify); D3e=sp.Matrix(D3A).applyfunc(sp.nsimplify); Ce=sp.Matrix(C).applyfunc(sp.nsimplify)
Je=(1-p)**2*Ae+p*(1-p)*(D2e+D3e)+p**2*Ce
print("identity holds:", sp.simplify(tot-Je)==sp.zeros(16,16))
print("weights sum", sp.simplify(sum(r+s*s6 for _,_,_,r,s in base)))
pickle.dump((base,Gxz),open('gen.pkl','wb'))
