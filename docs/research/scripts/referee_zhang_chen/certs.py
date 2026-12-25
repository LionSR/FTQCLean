"""Referee's reconstruction of the Zhang-Chen certificates (SM S7, S8) with sympy: numerators of
T-A, (T-A)^2-B^2 G, E=T-A-H/(s+1), E^2-B^2G/4 after the stated substitutions; check that every
coefficient is positive and compare the constant terms with the paper."""
import sympy as sp
x, y = sp.symbols('x y', nonnegative=True)
def AB(t, r):
    A = sp.Rational(3)*(r+4*t-1)*(2*r+12*t-3)/(r+12*t-3)**2
    B = sp.Rational(9)*(r+8*t)*(r+4*t-1)/(r+12*t+1)**2
    G = sp.Rational(2)*r/(3*(r+8*t-2))
    return A, B, G
def T(t, s): return (18*t-5*s-1)**2/(8*t*(16*t-5*s-1))
def numer_pos(expr, name):
    num, den = sp.fraction(sp.together(sp.simplify(expr)))
    num = sp.expand(num); den = sp.factor(den)
    poly = sp.Poly(num, x, y)
    coeffs = poly.coeffs()
    allpos = all(c > 0 for c in coeffs)
    # sign of denominator on the domain: check it is a product of positive factors
    print(name, 'numerator terms', len(coeffs), 'all coefficients > 0:', allpos,
          '| constant term', poly.coeff_monomial(1), '| denominator', den)
    return poly, den
# S7.1: x=r-2, y=s-4, t=(x+y+6)/2
r = x+2; s = y+4; t = (x+y+6)/2
A, B, G = AB(t, r); Tt = T(t, s)
numer_pos(Tt-A, 'T-A (P1)')
numer_pos((Tt-A)**2-B**2*G, '(T-A)^2-B^2G (P2)')
# S7.2: x=r-3, y=s-7, t=(x+y+10)/2
r = x+3; s = y+7; t = (x+y+10)/2
A, B, G = AB(t, r); Tt = T(t, s)
q0 = (r-1)/(3*(8*t+r-1)); H = 2*(1+3*q0)/(1-q0)**2
E = Tt-A-H/(s+1)
numer_pos(E, 'E (P3)')
numer_pos(E**2-B**2*G/4, 'E^2-B^2G/4 (P4)')
