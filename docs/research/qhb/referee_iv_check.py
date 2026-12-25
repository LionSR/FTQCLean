from mpmath import iv, mpf
from fractions import Fraction as Fr
iv.dps = 30
def I(x): return iv.mpf(x) if not isinstance(x,Fr) else iv.mpf(x.numerator)/x.denominator
def q_inf(x): return (1 - x/2)/(3*(5 - x))
def dec(x): q=q_inf(x); return 2*iv.log((5-x)/(6-x)) + iv.log(q) + 2*iv.log(1+iv.sqrt(q))
def inc(x): return x/(5-x) - 4*iv.log((14-5*x)/(18-5*x))
c = 2*iv.log(I(2))
K=4000; best=None; arg=None
for i in range(K):
    a=I(Fr(2*i,K)); b=I(Fr(2*(i+1),K))
    u=(c+dec(a)+inc(b)).b
    if best is None or u>best: best,arg=u,i
print("certified max Phi_inf upper bound (K=4000):", best, "at interval", arg)
t=I(60)
eps = 1/(12*t) + 2/(3*t) + I(4)/(9*t) + iv.sqrt(I(1)/15)*2/(3*t) + 6/t
print("eps(60) enclosure:", eps, " best+eps<0:", (best+eps.b) < 0)
print("7.367/60 =", I(Fr(7367,60000)), " sum of constants*t:", (1/I(12)+I(2)/3+I(4)/9+iv.sqrt(I(1)/15)*2/3+6))
def G4(T):
    t=I(T); f=(6*t-1)/(5*t-1)*I(15)/14; f*=(I(5)/6)**3; f*=(15*t-12)/(14*t-12)
    f*=16*t*(t-1)/(9*(5*t-4)**2); f*=(1+iv.sqrt(I(1)/15))**4
    for sg in (1,2,3): f/=((14*t-1-5*sg)/(18*t-1-5*sg))**2
    return f
def G5(T):
    t=I(T); f=(6*t-1)/(5*t-1)*I(15)/14; f*=(I(5)/6)**4; f*=15*(t-1)/(14*t-15)
    f*=32*t/(iv.sqrt(I(15))**5*(t-1)); f*=(1+iv.sqrt(I(1)/15))**5
    for sg in (1,2,3,4): f/=((14*t-1-5*sg)/(18*t-1-5*sg))**2
    return f
print("G4(60)",G4(60)," G5(60)",G5(60))
# direct check of Phi(t,s)<0 (the actual Phi, not Phi_inf) for 60<=t<=400, 4<=s<=2t-2
mx=None
for T in list(range(60,401)):
    t=I(T); n0=6*t-1
    for s in range(4,2*T-1):
        S=I(s); Rp=3*(5*t-2-S)
        q=(t-S/2)/Rp
        Phi=2*iv.log(1-t/(n0-S)) + 1/(12*t) + 2*iv.log(I(2)) + iv.log(q) + 3*S/Rp + 2*iv.log(1+iv.sqrt(q)) - 4*iv.log(1-4*t/(18*t-6-5*S))
        if mx is None or Phi.b>mx[0]: mx=(Phi.b,T,s)
print("max actual Phi over 60<=t<=400:", mx)
