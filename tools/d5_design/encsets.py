import sys, itertools
sys.path.insert(0,'/home/user/FTQCLean/tools/d5_design')
from design import *
# class of x mod C: (syndrome, parity) ; weight of coset mod C
def clsC(x): return redC(x)
def clsD(x): return redD(x)
# coset weights
wC={}; wD={}
for w in range(0,18):
    for c in itertools.combinations(range(17),w):
        v=sum(1<<q for q in c)
        wC.setdefault(redC(v),w); wD.setdefault(redD(v),w)
    if len(wC)==512 and len(wD)==256: break
def E1(st,kind):
    c=Circ(); A=c.q(17); ENC[(st,kind)](c,A)
    dets,midx,ml=detectors(c)
    sf=single_faults(c,A,dets,midx)
    return set((redC(x),redD(z)) for i,ss in sf for (d,x,z) in ss), len(c.ops)
for st in '0':
  F,nF=E1(st,'F'); Dd,nD=E1(st,'D')
  print('ops',nF,nD,'E1 sizes',len(F),len(Dd))
  for name,S in (('F',F),('D',Dd)):
    print(name,'max x coset wt',max(wC[x] for x,z in S),'max z wt mod Cperp',max(wD[z] for x,z in S))
  xF=set(x for x,z in F); xD=set(x for x,z in Dd)
  common=[x for x in xF&xD if wC[x]>2]
  print('X classes common F/D with wt>2:',len(common),'of',len(xF&xD))
  common2=[x for x in xF if wC[x]>2]
  print('F self (same encoder) classes wt>2:',len(common2))
