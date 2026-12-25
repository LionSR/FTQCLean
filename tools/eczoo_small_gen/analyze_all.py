import sys
sys.path.insert(0, '/tmp/claude-0/s/057339330506/scratchpad/gen')
from specs import *
from gf2 import *
from math import comb
def is_css_form(rows):
    return all(set(r) <= set('XI') or set(r) <= set('ZI') for r in rows)
for sp in SPECS:
    rows = rows_of(sp)
    n = len(rows[0])
    G = parse_paulis(rows)
    ok = all(symp(a,b)==0 for a in G for b in G)
    r = rank([vec(n,g) for g in G])
    css = is_css_form(rows)
    zn, zk, zd = sp['zoo']
    info = f"{sp['id']:30s} n={n} m={len(rows)} rank={r} comm={ok} css={css}"
    if not ok: print(info, 'NONCOMMUTING'); continue
    k = n - r
    if css:
        HX = [g[0] for g in G if g[0]]; HZ = [g[1] for g in G if g[1]]
        LX, LZ = css_frame(HX, HZ, n)
        dX, _ = bin_min_logical(HZ, LZ, n); dZ, _ = bin_min_logical(HX, LX, n)
        d = min(dX, dZ); cost = sum(comb(n,t) for t in range(max(dX,dZ)))
        info += f" k={k} dX={dX} dZ={dZ}"
    else:
        cost = sum(comb(n,t)*3**t for t in range(zd))
        if cost > 200000: print(info, 'k', k, 'COST', cost); continue
        LX, LZ = logical_frame(n, [g for g in G if True] if r==len(G) else None)
        d, *_ = stab_distance(n, G, LX+LZ)
        info += f" k={k} d={d}"
    st = 'agree' if (n,k,d)==(zn,zk,zd) else f'DISAGREE zoo={sp["zoo"]}'
    print(info, 'cost', cost, st)
