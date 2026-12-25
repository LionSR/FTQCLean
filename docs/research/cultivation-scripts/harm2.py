import os  # read sibling scripts from this folder
if "__file__" in globals(): os.chdir(os.path.dirname(os.path.abspath(__file__)))
import sys, itertools, random, numpy as np
exec(open('harm.py').read().split("# families")[0])
# all stabilizer-shaped patterns (k small) or random ones
rk=Hr.shape[0]
res={}
trials = range(1<<rk) if rk<=12 else (random.getrandbits(rk) for _ in range(int(sys.argv[2])))
harm=0; tot=0; minbd=None; minw=None
for mask in trials:
    x=np.zeros(n,dtype=np.uint8)
    for i in range(rk):
        if mask>>i&1: x^=Hr[i]
    if not x.any(): continue
    v=c1(x); tot+=1
    if v is None: continue
    if abs(v)>1e-9:
        harm+=1; b_=bd(x); w=int(x.sum())
        if minbd is None or b_<minbd[0]: minbd=(b_,w)
        if minw is None or w<minw: minw=w
print("k",k,"stabilizer patterns",tot,"harmful",harm,"min boundary (bd,weight)",minbd,"min weight",minw)
