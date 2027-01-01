import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as Fr
from math import prod
import numpy as np
from scipy.optimize import linprog
from rains_closed_form import kraw_table
def parts(t, p, q, r, Kt):
    n=6*t-1; P=2**(n-1); d=2*t+1
    pe=[prod(i-2*k for k in range(t+1,3*t)) for i in range(n+1)]
    po=[prod(i-2*k-1 for k in range(t+1,3*t)) for i in range(n+1)]
    Dm=[(i-2*t)*(i+p)*pe[i] for i in range(n+1)]
    Dp=[(i*i+q*i+r)*po[i] for i in range(n+1)]
    g=[Fr(Dp[i]+Dm[i])/2 for i in range(n+1)]; h=[Fr(Dp[i]-Dm[i])/2 for i in range(n+1)]
    N4=4**n
    wB=[sum(g[i]*Kt[i][j] for i in range(n+1))/N4 for j in range(n+1)]
    wS=[sum(h[i]*Kt[i][j] for i in range(n+1))/N4 for j in range(n+1)]
    w=[g[i]-(-1)**i*h[i]-P*wB[i] for i in range(n+1)]
    return n,P,d,wB,wS,w
def constraints(t,Kt):
    # all quantities affine in (p,q,r): evaluate at basis points
    base=parts(t,0,0,0,Kt)
    cols=[parts(t,*e,Kt) for e in ((1,0,0),(0,1,0),(0,0,1))]
    n,P,d=base[0],base[1],base[2]
    rows=[]  # each: (const, coeffs) meaning const + c.x >= 0  (with overall sign s to be chosen)
    def add(idx,j,scale=1):
        c0=base[idx][j]; cs=[cols[k][idx][j]-c0 for k in range(3)]
        rows.append((scale*c0,[scale*c for c in cs]))
    for j in range(n+1): add(4,j)            # wS >= 0
    for i in range(1,n+1):
        if i==d:
            # w_d + 9 P (-wB_d) ... relaxed: w_d - 9P wB_d >= 0  (wB_d <= 0)
            c0=base[5][d]-9*P*base[3][d]; cs=[(cols[k][5][d]-base[5][d])-9*P*(cols[k][3][d]-base[3][d]) for k in range(3)]
            rows.append((c0,cs))
        else: add(5,i)
    for j in range(d,n+1): add(3,j,-1)       # wB_j <= 0 for j >= d
    return rows, base
def find(t):
    Kt=kraw_table(6*t-1)
    rows,base=constraints(t,Kt)
    for s in (1,-1):
        A=[[-s*float(c) for c in cs] for c0,cs in rows]; b=[s*float(c0) for c0,cs in rows]
        # w_0 > 0: s*(w0) >= 1 (scale)
        c0=base[5][0]; cs=[parts(t,*e,Kt)[5][0]-c0 for e in ((1,0,0),(0,1,0),(0,0,1))]
        A.append([-s*float(c) for c in cs]); b.append(s*float(c0)-1e-9)
        res=linprog([0,0,0],A_ub=A,b_ub=b,bounds=[(-1e4,1e4)]*3,method='highs')
        if res.status==0: return s,res.x
    return None
for t in (1,2,3,4):
    print(t, find(t), flush=True)
