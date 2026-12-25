from fractions import Fraction as F
from survey_tail import s_F
def ell(t,k):
    d=F(k)*(2*t-k+1)
    return F(7)*(k-t)**2/d if d!=0 else F(0)
def qa(t,n,s,d):
    A=lambda w: 8*(n-w)+w; B=lambda w: 8*(n-w); be=8*n-7*t+1; ga=n*(n+7*t-1); s=F(s)
    if d==2: return -9*B(s)*B(s+1)
    if d==1: return 9*(A(s)*B(s)+B(s)*A(s+1))-9*be*B(s)
    if d==0: return -9*(A(s)**2+(s+1)*B(s)+s*B(s-1))+9*be*A(s)+81*ga
    if d==-1: return 9*s*(A(s)+A(s-1))-9*be*s
    return -9*s*(s-1)
def tailok(t,n,s):
    km2=qa(t,n,s,-2); km1=km2+qa(t,n,s,-1); k0=km1+qa(t,n,s,0); k1=k0+qa(t,n,s,1); k2=k1+qa(t,n,s,2)
    g=1/(ell(t,s+2)-1) if s+2<=2*t and ell(t,s+2)>1 else F(0)
    if not (km1>=0 and k0>=0 and k1>=0 and k2>=0): return False
    if s+2<=2*t and not ell(t,s+2)>1: return False
    if not ell(t,s)>0: return False
    if s+1<=2*t and not ell(t,s+1)>0: return False
    den=ell(t,s)*ell(t,s+1)
    lhs=km1+k0/ell(t,s)+((k1+k2*g)/den if den!=0 else 0)
    return lhs <= -km2*ell(t,s-1)
for t,n in [(100,424),(100,445),(320,1356),(127,538),(30,128)]:
    first=None
    for s in range(2*t,t+1,-1):
        if not tailok(t,n,s): first=s+1; break
    print(t,n,"TailOK holds for s >=",first,"; survey s_F =",s_F(t,n))
