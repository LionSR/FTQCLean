import sys; sys.path.insert(0,'.')
from gf2 import *
n=23
g = sum(1<<e for e in [0,2,4,5,6,10,11])
G = [g<<i for i in range(12)]
H = nullspace(G, n)
print(len(H), rank(H))
# check C^perp subset C
assert all(dot(a,b)==0 for a in H for b in H)
LX, LZ = css_frame(H, H, n)
print(LX, LZ, popcount(LX[0]), popcount(LZ[0]))
# min weight of codewords of G
ws = set()
for c in range(1, 1<<12):
    v=0
    for i in range(12):
        if c>>i&1: v^=G[i]
    ws.add(popcount(v))
print(sorted(ws))
