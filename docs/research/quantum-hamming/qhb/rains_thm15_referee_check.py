# Independent check of docs/research/rains/rains_thm15_proof.md. Written from the definitions only.
from math import comb, factorial as f
from fractions import Fraction as Q
import sympy as sp
def poly_mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def kraw(n,j,z): # the definition in Krawtchouk.lean
    return sum((-1)**m*3**(j-m)*comb(z,m)*comb(n-z,j-m) for m in range(j+1))
def weight(n,r,wB,wS,i,K): # shadowLPWeight, by definition
    return sum(wB[j]*(K[j][i]-(2**r if i==j else 0))-wS[j]*(-1)**i*K[j][i] for j in range(n+1))
def closed(t):
    n=6*t-2; p=2**(2*t-1); v=[0]*(n+1); u=[0]*(n+1); w=[0]*(n+1)
    for m in range(t+1): v[2*m]=p*(2*t-m)*f(3*t-1-m)//f(t-m)
    for m in range(t):
        v[2*m+1]=p*(6*t-4-m)*f(3*t-2-m)//f(t-1-m)
        u[2*m]=p*f(3*t-1-m)//f(t-1-m); u[2*m+1]=p*3*m*f(3*t-2-m)//f(t-1-m)
        w[2*m]=3*p*f(3*t-1-m)//f(t-1-m); w[2*m+1]=3*p*(3*t-2-m)*f(3*t-2-m)//f(t-1-m)
    return n,v,u,w
def Dm(t,i):
    r=2*i-5*t
    for k in range(t+1,3*t): r*=i-2*k
    return r
def Dp(t,i):
    r=2*i-15*t+8
    for k in range(t,3*t-1): r*=i-2*k-1
    return r
TM=30
for t in range(1,TM+1):
    n,v,u,w=closed(t); r=n-1
    K=[[kraw(n,j,i) for i in range(n+1)] for j in range(n+1)]
    if t<=8: # orthogonality used for the inversion
        assert all(sum(K[i][j]*K[j][l] for j in range(n+1))==(4**n if i==l else 0) for i in range(n+1) for l in range(n+1))
    for i in range(n+1):   # (I) and (II) and Lemma A
        assert sum(v[j]*K[j][i] for j in range(n+1))==2**(n-2)*(Dp(t,i)+Dm(t,i))
        assert sum(u[j]*K[j][i] for j in range(n+1))==2**(n-2)*(Dp(t,i)-Dm(t,i))
    # integer certificate wB=v, wS=u in the literal library format gives 2^r * w
    W=[weight(n,r,v,u,i,K) for i in range(n+1)]
    assert W==[2**r*x for x in w]
    d=2*t+1
    assert all(v[j]<=0 for j in range(d,n+1)) and all(x>=0 for x in u) and W[0]>0 and all(x>=0 for x in W)
    assert w[0]==3*2**(2*t-1)*f(3*t-1)//f(t-1)
    assert all(Q(u[2*k],1)==Q(v[0],2)*Q(comb(t-1,k),comb(3*t-1,k)) for k in range(t))
    if t<=6: # the lift, for every m, literally in the library format
        for m in range(1,n):
            nn=n-m; KK=[[kraw(nn,j,i) for i in range(nn+1)] for j in range(nn+1)]
            B=[2**m*sum(comb(m,k)*v[l+k] for k in range(m+1)) for l in range(nn+1)]
            S=[4**m*u[l+m] for l in range(nn+1)]
            WW=[weight(nn,nn-1,B,S,i,KK) for i in range(nn+1)]
            assert WW==[sum(comb(m,k)*W[l+k] for k in range(m+1)) for l in range(nn+1)]
            assert all(B[j]<=0 for j in range(d,nn+1)) and min(S)>=0 and WW[0]>0 and min(WW)>=0
print("definition-level checks: t <=",TM,"; lift: every 1<=m<=n-1, t<=6")
# symbolic in t
t,s,z,x,i=sp.symbols('t s z x i')
U=s*(2+s); Qm=-2*(U-4*t*(1+s)**2)+(2-t)*U; Qp=(1+s)*(-2*(U-4*t*(1+s)**2)+(8-11*t)*U)
P=t*(1+z**2)+(5*t-3)*z-(3*t-3)*z**3; Pu=2*t*z**2+3*(t-1)*z-3*(3*t-1)*z**3
sub=lambda p: sp.expand(sp.simplify(p.subs(z,-s/(4+3*s))*(4+3*s)**3))
R=sub(P);Ru=sub(Pu)
print("R-4(Qp+Qm) =",sp.expand(R-4*(Qp+Qm)),"; Ru-4(Qp-Qm) =",sp.expand(Ru-4*(Qp-Qm)))
print("R =",sp.collect(R,s)," Ru =",sp.collect(Ru,s))
zz=-s/(4+3*s)
print([sp.simplify(e) for e in (1+3*zz-4/(4+3*s),1-zz-4*(1+s)/(4+3*s),1+zz-2*(2+s)/(4+3*s),sp.diff(zz,s)+4/(4+3*s)**2)])
n=6*t-2
print("exp(4+3s) =",sp.expand((2*t+1)-2-(n-i)-(i-2*t-1)+(2*t+1))," exp 2 =",sp.expand(2+2*(n-i)+2*(i-2*t-1)-(2*t+1)-(6*t-5)))
# integration by parts, exact: the difference of the integrands is a total derivative
F=(1+s)**(i-2*t-1); e1=U**(-2*t)
d1=(2*i-5*t)*F*e1-F*U**(-2*t-1)*Qm-sp.diff(2*(1+s)*F*e1,s)
d2=(2*i-15*t+8)*(1+s)*F*e1-F*U**(-2*t-1)*Qp-sp.diff(2*(1+s)**2*F*e1,s)
print("total derivatives:",[sp.simplify(sp.expand(sp.simplify(d/(F*U**(-2*t-1))))) for d in (d1,d2)])
# series
l=sp.symbols('l')
G=(1-x)**(-2*t)
for name,a,b in (("t+l",t,1),("5t-3+l",5*t-3,1),("l",0,1),("3(t-1-l)",3*(t-1),-3)):
    gf=a*G+b*x*sp.diff(G,x); print(name, sp.factor(sp.simplify(gf*(1-x)**(2*t+1))))
# half-integer binomial as a residue, tested as coefficient extraction for all i, t<=5
def res(expr,k): # coefficient of s^k in a rational power series
    return sp.series(expr,s,0,k+1).removeO().coeff(s,k)
for T in (1,2,3):
    for I in range(0,6*T-1):
        c=2**(2*T)*f(2*T-1)
        a=c*(2*I-5*T)*res((1+s)**(I-2*T-1)*(2+s)**(-2*T),2*T-1)
        b=c*(2*I-15*T+8)*res((1+s)**(I-2*T)*(2+s)**(-2*T),2*T-1)
        assert a==Dm(T,I) and b==Dp(T,I)
print("residue forms of Dm, Dp: t<=3, every i")
