import numpy as np
from common import *
import cvxpy as cp
exec(open('witness.py').read().split("for p0 in")[0])
v,W=witness(0.615)
g=lambda p: np.trace(W@np.real(choi(p)))
ps=np.array([0.,0.5,1.]); gs=np.array([g(p) for p in ps])
c=np.polyfit(ps,gs,2); c=c/c[0]; print("monic quadratic coeffs",c)
r=np.roots(c); print(r)
from fractions import Fraction
print([Fraction(x).limit_denominator(200) for x in c])
