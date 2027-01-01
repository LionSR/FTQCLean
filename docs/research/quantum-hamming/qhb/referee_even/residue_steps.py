import sympy as sp
from math import factorial as fa, comb, prod
z,s=sp.symbols('z s')
def coef(expr,var,k,order):
    return sp.series(expr,var,0,order).removeO().coeff(var,k)
def res(expr):  # residue at s=0
    return sp.residue(expr,s,0)
ok=True
for t in range(0,4):
    n=6*t+3; r=n-1; C=2**(2*t)*fa(2*t+1)
    for i in range(0,n+1):
        Dm=prod(i-2*k for k in range(t+1,3*t+2)); Dp=prod(i-1-2*k for k in range(t+1,3*t+2))
        # step 2: coefficient forms
        cB=coef((1+3*z)**(n-i)*(1-z)**(i-2*t-2)*(1+z)**(-2*t-1),z,2*t+1,2*t+3)
        cS=2*coef(z*(1+3*z)**(n-i)*(1-z)**(i-2*t-2)*(1+z)**(-2*t-2),z,2*t+1,2*t+3)
        RB=-2**(6*t+3)*res((1+s)**(i-2*t-2)*s**(-2*t-2)*(2+s)**(-2*t-1))
        RS= 2**(6*t+3)*res((1+s)**(i-2*t-2)*s**(-2*t-1)*(2+s)**(-2*t-2))
        # step 3: residue forms of Dm, Dp
        u=s*(2+s)
        RDm=2**(2*t+2)*fa(2*t+1)*res((1+s)**(i-2*t-1)*u**(-2*t-2))
        RDp=2**(2*t+2)*fa(2*t+1)*res((1+s)**(i-2*t-2)*u**(-2*t-2))
        g=-sp.Rational(Dp+Dm,2); h=sp.Rational(Dm-Dp,2)
        checks=[cB==RB, cS==RS, RDm==Dm, RDp==Dp, C*cB==2**r*g, C*cS==2**r*h]
        if not all(checks): ok=False; print("FAIL",t,i,checks)
    print("t",t,"done")
print("residue steps ok:",ok)
