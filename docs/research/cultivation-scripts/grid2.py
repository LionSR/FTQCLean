import os  # read sibling scripts from this folder
if "__file__" in globals(): os.chdir(os.path.dirname(os.path.abspath(__file__)))
import math
def cuts(W,H,x1,x2,y1,y2):
    g = (x2-x1)*((y1>0)+(y2<H)) + (y2-y1)*((x1>0)+(x2<W))
    if y1==0: t = (x1>0) + (x2<W) + (x2-x1)*(y2<H)
    else: t = (x2-x1)*(1+(y2<H))
    return t,g
def run(k,R):
    d=2*k+1; n=4*k*k+2*k+1; H=math.isqrt(n); W=-(-n//H)
    best=None
    for x1 in range(W):
     for x2 in range(x1+1,W+1):
      for y1 in range(H):
       for y2 in range(y1+1,H+1):
        if x1==0 and y1==0: continue
        if (x2-x1)*(y2-y1)<d: continue
        t,g=cuts(W,H,x1,x2,y1,y2); c=t+R*g
        if best is None or c<best[0]: best=(c,t,g,x2-x1,y2-y1)
    return d,best
for R in (1,2,4,8):
    print("R",R,[ (k,)+run(k,R) for k in (4,8,16,32,64)])
