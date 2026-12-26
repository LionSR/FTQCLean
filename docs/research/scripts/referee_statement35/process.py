"""Simulate Step 2 (adversarial noise adds tiles, stage by stage, a tile of family k only if all tiles of
families < k within two cells are present; per round each eligible missing tile is added with prob. pi),
check that the rule changes nothing in any round, then run VBK's Algorithm 1 (8 directions, Tmax rounds
each, no noise) and report: syndrome cleared?, logical class (overlap with an X logical)."""
import sys, json, random, itertools
from lat import build
from sweep import Sweep
from sheet import sheet, xlogical, logical
L=int(sys.argv[1]); pi=float(sys.argv[2]); tau=int(sys.argv[3]); runs=int(sys.argv[4]); fn=sys.argv[5]
lat=build(L,'A'); S=sheet(lat); xl=xlogical(lat)
idx={tuple(map(tuple,sorted(f['cube']))):i for i,f in enumerate(lat['faces'])}
data=json.load(open(fn)); W8=list(itertools.product((1,-1),repeat=3))
sws={w:Sweep(lat,w) for w in W8}
for wk,d in data.items():
    w=tuple(int(c) for c in wk.strip('()').split(',')); sw=sws[w]
    tiles=[(k,tuple(t['cell']),frozenset(idx[tuple(map(tuple,f))] for f in t['faces'])) for k,fam in enumerate(d['families']) for t in fam]
    res=[]
    for run in range(runs):
        rnd=random.Random(run); present=set(); E=set(); moved=0
        for k in range(3):
            for r in range(tau):
                for i,(kk,c,t) in enumerate(tiles):
                    if kk!=k or i in present: continue
                    if any(tiles[j][0]<k and j not in present and max(abs(c[0]-tiles[j][1][0]),abs(c[1]-tiles[j][1][1]))<=16 for j in range(len(tiles))): continue
                    if rnd.random()<pi: present.add(i); E^=t
                E2=sw.step(E)
                if E2!=E: moved+=1; E=E2
        holes=len(tiles)-len(present)
        H=E^S
        for w2 in W8:          # Algorithm 1, Tmax = 2L
            for _ in range(2*L): E=sws[w2].step(E)
        res.append((moved,holes,len(sws[w2].syndrome(E))==0,logical(lat,E,xl)))
    print(L,w,'pi',pi,'tau',tau,'(rounds in which the rule moved something, holes, syndrome cleared, logical class):',res,flush=True)
