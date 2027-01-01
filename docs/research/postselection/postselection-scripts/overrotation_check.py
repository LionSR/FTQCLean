"""Phase-3 check: over-rotated T gates in the Z-flagged d = 3 check (Chan et al. Fig. 8).

The 14 over-rotation terms are Z on each data qubit after the first T layer (position (True, 0))
and before the last (position (False, 16)), in the fault list of FlaggedCertificate (same order).
Result: no single term or pair is harmful; 28 of the 364 triples are (21 with two early and one
late rotation, 7 with three late rotations on a weight-3 Z logical); no 4-set is harmful.
See cultivation_coherent_circuit.md, section 12, and FT/Postselection/MagicCheck/OverRotation.lean.
"""
import random, itertools
cnots=[(1,0),(11,10),(7,8),(5,6),(2,3),(14,13),(3,4),(6,9),(6,4),(11,9),(3,1),(6,7),(11,14),(6,3),(11,12),(6,11)]
P=[(1,0),(1,1),(0,1)]
pos=[((True,0),[]),((True,6),cnots[:6]),((True,8),[(3,4),(6,9)]),((True,10),[(6,4),(11,9)]),((True,13),[(3,1),(6,7),(11,14)]),
((True,15),[(6,3),(11,12)]),((True,16),[(6,11)]),((False,0),[]),((False,1),[(6,11)]),((False,3),[(11,12),(6,3)]),
((False,6),[(11,14),(6,7),(3,1)]),((False,8),[(11,9),(6,4)]),((False,10),[(6,9),(3,4)]),((False,16),list(reversed(cnots[:6])))]
faults=[]
for k,l in pos:
    for q in range(15):
        if k==(True,0) and q in (4,9): continue
        for a,b in P: faults.append((k,a<<q,b<<q))
    for g in l:
        for a in P:
            for b in P: faults.append((k,(a[0]<<g[0])^(b[0]<<g[1]),(a[1]<<g[0])^(b[1]<<g[1])))
assert len(faults)==912
def cx(e,g):
    x,z=e
    if x>>g[0]&1: x^=1<<g[1]
    if z>>g[1]&1: z^=1<<g[0]
    return (x,z)
def frameM(k,e):
    b,i=k
    if b:
        for g in cnots[i:]: e=cx(e,g)
        r=e[1]>>6&1; e=(e[0]&32703,e[1]&32703)
        for g in reversed(cnots): e=cx(e,g)
        return (r,e[0],e[1])
    for g in list(reversed(cnots))[i:]: e=cx(e,g)
    return (0,e[0],e[1])
fr=None
fr={}
# Z terms at T locations: (True,0) Z on data qubits, (False,16) Z on data
D=[0,3,6,8,10,12,13]
terms=[]
for k,x,z in faults:
    if k in [(True,0),(False,16)] and x==0 and bin(z).count('1')==1 and (z.bit_length()-1) in D:
        terms.append((k,x,z))
print(len(terms))
fr=[frameM(k,(x,z)) for k,x,z in terms]
import itertools
dq=[6,3,10,0,12,8,13]
gat=lambda m: sum(((m>>q)&1)<<i for i,q in enumerate(dq))
faces=[15,51,85]
def K(m): return all(bin(m&f).count('1')%2==0 for f in faces)
stab=[0]
for f in faces: stab=stab+[s^f for s in stab]
def fine(a,b):
    if not K(a): return True
    if a not in stab: return False
    for c in range(128):
        if c&a==c and K(b^c) and (b^c) not in stab: return False
    return True
def harmful(f):
    r,x,z=f
    if r or z&18598 or x&528: return False
    a,b=gat(x),gat(z)
    return not(fine(a,b) or fine(a^127,b))
for n in (1,2,3,4):
    cnt=0; ex=None
    for S in itertools.combinations(range(len(terms)),n):
        f=(0,0,0)
        for i in S: f=(f[0]^fr[i][0],f[1]^fr[i][1],f[2]^fr[i][2])
        if harmful(f): cnt+=1; ex=ex or [terms[i] for i in S]
    print(n,cnt,ex)
print([ (terms[i],fr[i]) for i in range(len(terms))])
idx=[faults.index(t) for t in terms]
print(idx)
dqinv={q:i for i,q in enumerate(dq)}
hs=[]
for S in itertools.combinations(range(len(terms)),3):
    f=(0,0,0)
    for i in S: f=(f[0]^fr[i][0],f[1]^fr[i][1],f[2]^fr[i][2])
    if harmful(f): hs.append(tuple(('A' if terms[i][0][0] else 'B')+str(dqinv[terms[i][2].bit_length()-1]) for i in S))
print(hs)
