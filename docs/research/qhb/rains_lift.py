from math import comb
def kraw(n,j,z): return sum((-1)**s*3**(j-s)*comb(z,s)*comb(n-z,j-s) for s in range(j+1))
def W(n,r,wB,wS,i):
    return sum(wB.get(j,0)*(kraw(n,j,i)-(2**r if i==j else 0)) - wS.get(j,0)*((-1)**i*kraw(n,j,i)) for j in range(n+1))
def ok(n,r,wB,wS,d):
    w=[W(n,r,wB,wS,i) for i in range(n+1)]
    return all(v>=0 for v in wS.values()) and all(wB.get(j,0)<=0 for j in range(d,n+1)) and w[0]>0 and all(x>=0 for x in w[1:]), w
CERT={ # t: (N, wB, wS) from StabCode RainsSmall
 4:(22,{0:2640,1:2400,2:840,3:684,4:216,5:144,6:40,7:17,8:4},{0:1320,2:360,3:108,4:72,5:48,6:8,7:9}),
 5:(28,{0:20020,1:18590,2:6435,3:5500,4:1760,5:1320,6:385,7:230,8:60,9:22,10:5},{0:10010,2:2860,3:660,4:660,5:330,6:110,7:90,8:10,9:12}),
 6:(34,{0:49504,1:46592,2:16016,3:14105,4:4550,5:3640,6:1092,7:754,8:208,9:112,10:28,11:9,12:2},{0:24752,2:7280,3:1365,4:1820,5:728,6:364,7:234,8:52,9:48,10:4,11:5}),
 7:(40,{0:1085280,1:1031016,2:352716,3:317016,4:102816,5:85680,6:26180,7:19600,8:5600,9:3570,10:945,11:462,12:112,13:32,14:7},{0:542640,2:162792,3:25704,4:42840,5:14280,6:9520,7:5040,8:1680,9:1260,10:210,11:210,12:14,13:18}),
}
def lift(m,wB,wS):
    LB={}; 
    for l in range(0,max(wB)+1):
        v=2**m*sum(comb(m,k)*wB.get(l+k,0) for k in range(m+1))
        if v: LB[l]=v
    LS={l-m:4**m*v for l,v in wS.items() if l-m>=0}
    return LB,LS
allok=True
for t,(N,wB,wS) in CERT.items():
    d=2*t+1
    good,w=ok(N,N-1,wB,wS,d); print("t",t,"N",N,"base ok",good)
    for n in range(N-5,N+1):
        m=N-n; LB,LS=lift(m,wB,wS); g,wn=ok(n,n-1,LB,LS,d)
        wN=[W(N,N-1,wB,wS,i) for i in range(N+1)]
        pred=[sum(comb(m,k)*wN[l+k] for k in range(m+1)) for l in range(n+1)]
        print("  n",n,"ok",g,"identity",wn==pred)
        allok&= g and wn==pred
print("ALL",allok)
