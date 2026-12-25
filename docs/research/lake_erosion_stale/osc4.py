from osc3 import run
import sys
for v in [2,3,4,5,6,8,11,20]:
  for N in [10,40]:
    P={1:1}; M={2*v+1:0}
    for j in range(N+1):
        P[-v*(2*j+1)] = 2*N-2*j
        M[v*(2*j+1)] = 2*N-2*j+1
    T=4*N+20; L=(T+2)*v+10
    hist,tc=run(range(0,v+1),P,M,v,T,-L,L)
    print("v",v,"W",v+1,"N",N,"cleared at",tc, "max|pos|",max(abs(x) for h in hist for x in h))
