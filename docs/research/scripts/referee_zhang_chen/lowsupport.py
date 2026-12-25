"""Referee's checks of SM S8: exact formulas for C_s, I_s at s=2,3,5, the bounds C/I <= F_s(a) <= T,
the closed forms (S69), (S73), (S77), (S79), (S83)."""
import sympy as sp
from fractions import Fraction as Fr
from ratio import c as cfull
from steps import I, w, Vv
X = sp.symbols('x')
def Tq(t, s): return sp.Rational((18*t-5*s-1)**2, 8*t*(16*t-5*s-1))
fails = 0
for t in range(1, 41):
    n0 = 6*t-1
    for s, Cf, If, a, F in [
        (2, lambda t: 2*Vv(t-1, 6*t-3)+14*Vv(t-2, 6*t-3), lambda t: 2*w(t-1, 6*t-4)+4*w(t-2, 6*t-4),
         lambda t: Fr(t-1, 3*(5*t-2)), lambda a: (1+3*a)*(1+7*a)/((1-a)*(1+2*a))),
        (3, lambda t: 18*Vv(t-2, 6*t-4)+46*Vv(t-3, 6*t-4), lambda t: 12*w(t-2, 6*t-5)+8*w(t-3, 6*t-5),
         lambda t: Fr(t-2, 3*(5*t-2)), lambda a: (1+3*a)/(1-a)*(18+46*a)/(12+8*a)),
        (5, lambda t: 80*Vv(t-3, 6*t-6)+490*Vv(t-4, 6*t-6)+454*Vv(t-5, 6*t-6),
         lambda t: 60*w(t-3, 6*t-7)+160*w(t-4, 6*t-7)+32*w(t-5, 6*t-7),
         lambda t: Fr(t-3, 3*(5*t-3)), lambda a: (1+3*a)/(1-a)*(80+490*a+454*a*a)/(60+160*a))]:
        if s > 2*t-1: continue
        C = cfull(t, n0, s); Iv = I(t, n0-1, s)
        if C != Cf(t) or Iv != If(t):
            fails += 1; print('formula FAIL', s, t, C, Cf(t), Iv, If(t))
        ratio = Fr(C, Iv); Tts = Fr((18*t-5*s-1)**2, 8*t*(16*t-5*s-1))
        if s == 5 and t < 5:
            print('s=5 explicit t', t, 'C/I =', ratio, 'T =', Tts); continue
        Fv = F(a(t))
        if not (ratio <= Fv <= Tts):
            fails += 1; print('bound FAIL', s, t, float(ratio), float(Fv), float(Tts))
    if 2*t-1 >= 7 or t >= 2:
        s = 2*t-1
        if s >= 2:
            r1 = Fr(cfull(t, n0, s), I(t, n0-1, s))
            if r1 != Fr(t+1, t): fails += 1; print('S78 FAIL', t, r1)
print('low-support failures:', fails)
# closed forms
t = sp.symbols('t', positive=True)
def check(lhs, rhs, name):
    print(name, sp.simplify(lhs-rhs) == 0)
a2 = (t-1)/(3*(5*t-2)); F2 = (1+3*a2)*(1+7*a2)/((1-a2)*(1+2*a2))
check(Tq.__call__ if False else ((18*t-11)**2/(8*t*(16*t-11)) - F2),
      (26424*(t-1)**4+37764*(t-1)**3+21526*(t-1)**2+6075*(t-1)+729)/(8*t*(14*t-5)*(16*t-11)*(17*t-8)), 'S69')
a3 = (t-2)/(3*(5*t-2)); F3 = (1+3*a3)/(1-a3)*(18+46*a3)/(12+8*a3)
check((18*t-16)**2/(8*t*(16*t-16)) - F3,
      (3897*(t-2)**4+16032*(t-2)**3+23828*(t-2)**2+15024*(t-2)+3456)/(32*t*(t-1)*(7*t-2)*(47*t-22)), 'S73')
a5 = (t-3)/(3*(5*t-3)); F5 = (1+3*a5)/(1-a5)*(80+490*a5+454*a5**2)/(60+160*a5)
x5 = t-5
check((18*t-26)**2/(8*t*(16*t-26)) - F5,
      (131979*x5**5+2477928*x5**4+18612008*x5**3+69931704*x5**2+131509536*x5+99097600)/(20*t*(5*t-3)*(7*t-3)*(8*t-13)*(53*t-51)), 'S77')
check((18*t-5*(2*t-1)-1)**2/(8*t*(16*t-5*(2*t-1)-1)) - (t+1)/t, (t**2-t-1)/(t*(3*t+2)), 'S79')
x2 = t-2
check(1-9*t*(3*t-1)**2*(11*t-3)/(7*t-3)**4, (1510*x2**4+8801*x2**3+18951*x2**2+17783*x2+6091)/(7*x2+11)**4, 'S83')
