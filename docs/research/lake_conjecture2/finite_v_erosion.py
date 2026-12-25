import itertools, random, math
def anyons(E):
    S=set()
    for e in E:
        for x in (e,e+1): S^={x}
    return S
def sim(E,v,Tmax=400):
    lo=min(E)-5; hi=max(E)+6
    mp={};mm={}; hist=[]
    for t in range(Tmax):
        A=anyons(E); hist.append(sorted(A))
        if not A: return t,hist
        for _ in range(v):
            nmp={};nmm={}
            for r in range(lo,hi):
                nmp[r]=1 if (r-1) in A else (0 if mp.get(r-1,0)==0 else mp[r-1]+1)
                nmm[r]=1 if (r+1) in A else (0 if mm.get(r+1,0)==0 else mm[r+1]+1)
            mp,mm=nmp,nmm
        R=lambda x: mm[x]!=0 and (mp[x]==0 or mm[x]<mp[x])
        L=lambda x: mp[x]!=0 and (mm[x]==0 or mp[x]<mm[x])
        F=set(x for x in A if R(x))|set(x-1 for x in A if L(x))
        E=E^F
    return None,hist
worst={}
for v in (3,4,6):
  for W in range(2,15):
    for mask in range(1,2**W):
        E={i for i in range(W) if mask>>i&1}
        A=anyons(E); a,b=min(A),max(A); w=b-a
        T,h=sim(E,v)
        key=(v,w)
        if T is None: print("NOT CLEARED",v,sorted(E)); continue
        ratio=T/max(w,1)
        if key not in worst or T>worst[key][0]: worst[key]=(T,sorted(E))
for k in sorted(worst):
    v,w=k; T,E=worst[k]
    bound=w*(1+1/v)
    flag="VIOLATES W(1+1/v)" if T>bound else ""
    print(v,w,T,round(bound,2),flag, E if flag else "")

print("--- check shrinking bound after t0")
import math
bad=0
for v in (3,4):
  for W in range(2,15):
    for mask in range(1,2**W):
        E={i for i in range(W) if mask>>i&1}
        A=anyons(E); c,d=min(A),max(A); w=d-c
        T,h=sim(E,v)
        for t0 in [math.ceil(w/v)]:
          for t,As in enumerate(h):
            if t<t0 or not As: continue
            lo=c+(t-t0); hi=d-(t-t0)
            if min(As)<lo or max(As)>hi:
                bad+=1
                if bad<6: print("viol",v,sorted(E),"t",t,As,"bounds",lo,hi)
                break
print("violations",bad)
