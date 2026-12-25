import itertools, pickle, sympy as sp
from fractions import Fraction as Fr
B=list(itertools.product([0,1],repeat=4)); idx={b:i for i,b in enumerate(B)}
B2=list(itertools.product([0,1],repeat=2)); idx2={b:i for i,b in enumerate(B2)}
CUT={0:((0,2),(1,3)),1:((0,3),(1,2)),2:((0,1),(2,3))}   # 0 sep, 1 swap, 2 EB
cname={'sep':0,'swap':1,'EB':2}
def side(q,t): return (t[q[0]],t[q[1]])
cj=lambda z: z.conjugate()
psiz=[1 if (t[2]==t[0] and t[3]==(t[1]+t[0])%2) else 0 for t in B]
def M_of(f): return [[f(t,s) for s in B] for t in B]
Psi=M_of(lambda t,s: psiz[idx[t]]*psiz[idx[s]])
def Dz(M,j):
    def f(t,s):
        if t[j]!=s[j]: return 0
        tot=0
        for x in (0,1):
            tt=list(t); ss=list(s); tt[j]=x; ss[j]=x; tot+=M[idx[tuple(tt)]][idx[tuple(ss)]]
        return tot
    return M_of(f)
def add(*Ms):
    return [[sum(M[i][j] for M in Ms) for j in range(16)] for i in range(16)]
def sc(c,M): return [[c*x for x in r] for r in M]
D2=Dz(Psi,2); D3=Dz(Psi,3); D23=Dz(D3,2)
gstar=M_of(lambda t,s: ((-1)**(s[0]+s[2])) if tuple((s[k]+e)%2 for k,e in enumerate((0,1,0,1)))==t else 0)
W4=add(M_of(lambda t,s: 1 if t==s else 0), gstar, sc(-1,Psi))
def tr(M,N): return sum(M[i][j]*N[j][i] for i in range(16) for j in range(16))
print("tr W4 Psi", tr(W4,Psi), "tr W4 D2+D3", tr(W4,add(D2,D3)), "tr W4 D23", tr(W4,D23))
# lower certificates
def mix(t,s,Y): return tuple(s[k] if k in Y else t[k] for k in range(4))
def Gam(M,c):
    Y=CUT[c][1]; return M_of(lambda t,s: M[idx[mix(t,s,Y)]][idx[mix(s,t,Y)]])
def vv(u): return M_of(lambda t,s: u[idx[t]]*u[idx[s]])
# from exact.py
phi=[0,1,0,0,1,0,0,0,0,0,-1,0,0,0,0,-1]
lowP={0:[],1:[phi],2:[phi]}
lowQ={0:[[0,0,0,-1,0,0,1,0,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,-1,0,0,1,0,0,0],[0,0,0,0,0,0,0,0,-1,0,0,0,0,1,0,0],[0,-1,0,0,-1,0,0,0,0,0,1,0,0,0,0,1]],
      1:[[0,0,1,0,0,0,0,-1,0,-1,0,0,1,0,0,0],[0,0,0,-1,0,0,1,0,-1,0,0,0,0,1,0,0]],
      2:[[0,0,-1,0,0,0,0,1,0,-1,0,0,1,0,0,0],[0,0,0,1,0,0,-1,0,-1,0,0,0,0,1,0,0]]}
for c in range(3):
    rhs=add(*( [vv(u) for u in lowP[c]] + [Gam(add(*[vv(v) for v in lowQ[c]]),c)] ))
    print("lower cert cut",c, rhs==W4)
# upper data
base,Gxz=pickle.load(open('gen.pkl','rb'))
def pv(x,z,a):
    out=[0]*4
    for y in B2:
        yx=tuple((y[k]+x[k])%2 for k in range(2)); out[idx2[y]]=(-1)**((z[0]*yx[0]+z[1]*yx[1])%2)*a[idx2[yx]]
    return out
def prodZ(c,a,b):
    X,Y=CUT[c]
    return M_of(lambda t,s: a[idx2[side(X,t)]]*cj(a[idx2[side(X,s)]])*b[idx2[side(Y,t)]]*cj(b[idx2[side(Y,s)]]))
L=16
Rk=[];Sk=[];data=[]
for cut,a,b,r,s in base:
    c=cname[cut]; a=[complex(*z) for z in a]; b=[complex(*z) for z in b]
    N=int(round(sum(abs(z)**2 for z in a)*sum(abs(z)**2 for z in b)))
    Rk.append(Fr(int(r.p),int(r.q))*L/N); Sk.append(Fr(int(s.p),int(s.q))*L/N); data.append((c,a,b,N))
den=1
for x in Rk+Sk: den=sp.ilcm(den,x.denominator)
Rk=[int(x*den) for x in Rk]; Sk=[int(x*den) for x in Sk]
print("den",den,"R",Rk,"S",Sk)
sumR=None;sumS=None
for (c,a,b,N),R,S in zip(data,Rk,Sk):
    X,Y=CUT[c]
    for xs,zs in Gxz:
        a2=pv(side(X,xs),side(X,zs),a); b2=pv(side(Y,xs),side(Y,zs),b)
        P=prodZ(c,a2,b2)
        sumR=sc(R,P) if sumR is None else add(sumR,sc(R,P)); sumS=sc(S,P) if sumS is None else add(sumS,sc(S,P))
# J_{p*}: X0=(33A-48Bm+88C)/25, X1=(-12A+22Bm-32C)/25 with A=Psi/4,Bm=(D2+D3)/8, C=D23/16
# sum_k (w_k/16)(1/N_k) sum_g P = J  <=> sum (R_k + S_k sqrt6) P = den*16*... : w/16/N = (R+S√6)/(den*16)... since R = r*16/N*den -> r/N = R/(16 den); times 1/16 => R/(256 den)
K=256*den
# K*X0 = K/25*(33/4 Psi - 6 Bm' + 88/16 D23) where Bm'=D2+D3
from fractions import Fraction
def comb(a,b,c): return [[Fraction(K,25)*(a*Psi[i][j]+b*(D2[i][j]+D3[i][j])+c*D23[i][j]) for j in range(16)] for i in range(16)]
X0=comb(Fraction(33,4),Fraction(-48,8),Fraction(88,16)); X1=comb(Fraction(-12,4),Fraction(22,8),Fraction(-32,16))
print("rational part ok", all(sumR[i][j]==X0[i][j] for i in range(16) for j in range(16)))
print("sqrt6 part ok", all(sumS[i][j]==X1[i][j] for i in range(16) for j in range(16)))
print("K",K, "coeffs X0:", [Fraction(K,25)*Fraction(33,4),Fraction(K,25)*Fraction(-48,8),Fraction(K,25)*Fraction(88,16)], "X1:",[Fraction(K,25)*Fraction(-12,4),Fraction(K,25)*Fraction(22,8),Fraction(K,25)*Fraction(-32,16)])
pickle.dump((data,Rk,Sk,den,Gxz,lowP,lowQ),open('leandata.pkl','wb'))
# central term decompositions (sep cut = 0)
c2=[([0,1,0,0],[1,0,0,1]),([0,0,1,0],[0,1,1,0]),([1,0,0,0],[1,0,0,1]),([0,0,0,1],[0,1,1,0])]
c3=[([1,0,0,1],[1,1,1,1]),([1,0,0,1],[1,-1,1,-1]),([1,0,0,-1],[1,1,-1,-1]),([1,0,0,-1],[1,-1,-1,1])]
S2=add(*[prodZ(0,a,b) for a,b in c2]); S3=add(*[prodZ(0,a,b) for a,b in c3])
print("D2Psi = sum c2:", S2==D2, " 4*D3Psi = sum c3:", S3==sc(4,D3))
print("D23 == identity:", D23==M_of(lambda t,s: 1 if t==s else 0))
print("sum N_k R_k", sum(N*R for (c,a,b,N),R in zip(data,Rk)), "sum N_k S_k", sum(N*S for (c,a,b,N),S in zip(data,Sk)))
# emit lean data
def gi(z):
    z=complex(z); return f"⟨{int(round(z.real))}, {int(round(z.imag))}⟩"
def v2(a): return "v2 "+" ".join(f"({gi(x)})" if True else "" for x in a)
lines=[]
lines.append("def baseCut : Fin 10 → Fin 3 := ![" + ", ".join(str(c) for c,_,_,_ in data) + "]")
lines.append("def baseA : Fin 10 → Q2 → ℤ[i] := ![" + ",\n  ".join(v2(a) for _,a,_,_ in data) + "]")
lines.append("def baseB : Fin 10 → Q2 → ℤ[i] := ![" + ",\n  ".join(v2(b) for _,_,b,_ in data) + "]")
lines.append("def baseN : Fin 10 → ℤ := ![" + ", ".join(str(N) for *_,N in data) + "]")
lines.append("def Rw : Fin 10 → ℤ := ![" + ", ".join(map(str,Rk)) + "]")
lines.append("def Sw : Fin 10 → ℤ := ![" + ", ".join(map(str,Sk)) + "]")
def bits(t): return "![" + ", ".join(str(x) for x in t) + "]"
lines.append("def Gx : Fin 16 → Q4 := ![" + ", ".join(bits(x) for x,z in Gxz) + "]")
lines.append("def Gz : Fin 16 → Q4 := ![" + ", ".join(bits(z) for x,z in Gxz) + "]")
def v16(u): return "v16 ![" + ", ".join(str(x) for x in u) + "]"
z16=[0]*16
lines.append("def lowP : Fin 3 → Q4 → ℤ[i] := ![" + ", ".join(v16(lowP[c][0] if lowP[c] else z16) for c in range(3)) + "]")
for c in range(3):
    qs=lowQ[c]+[z16]*(5-len(lowQ[c]))
    lines.append(f"def lowQ{c} : Fin 5 → Q4 → ℤ[i] := ![" + ",\n  ".join(v16(q) for q in qs) + "]")
lines.append("def cenA : Fin 8 → Q2 → ℤ[i] := ![" + ", ".join(v2(a) for a,b in c2+c3) + "]")
lines.append("def cenB : Fin 8 → Q2 → ℤ[i] := ![" + ", ".join(v2(b) for a,b in c2+c3) + "]")
open('data.lean','w').write("\n".join(lines))
