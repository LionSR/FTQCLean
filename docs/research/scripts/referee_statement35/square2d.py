"""2D check of the remark in Statement 34 ext. (1): flat square loop, sweep rule with the in-plane
directions (1,1),(1,-1),(-1,1),(-1,-1), tau rounds each, no noise. Error = set of unit squares (faces)."""
import sys
def run(s,tau,rounds):
    E={(i,j) for i in range(s) for j in range(s)}
    dirs=[(1,1),(1,-1),(-1,1),(-1,-1)]
    for t in range(rounds):
        wx,wy=dirs[(t//tau)%4]
        # syndrome edges: horizontal edge ((i,j)->(i+1,j)) between faces (i,j-1),(i,j); vertical ((i,j)->(i,j+1)) between faces (i-1,j),(i,j)
        H={(i,j) for i in range(-2,s+3) for j in range(-2,s+3) if ((i,j-1) in E)!=((i,j) in E)}
        V={(i,j) for i in range(-2,s+3) for j in range(-2,s+3) if ((i-1,j) in E)!=((i,j) in E)}
        fl=set()
        verts={(i,j) for (i,j) in H}|{(i+1,j) for (i,j) in H}|{(i,j) for (i,j) in V}|{(i,j+1) for (i,j) in V}
        for (x,y) in verts:
            px=((x,y) in H) if wx==1 else ((x-1,y) in H)   # edge in +wx direction
            nx=((x-1,y) in H) if wx==1 else ((x,y) in H)
            py=((x,y) in V) if wy==1 else ((x,y-1) in V)
            ny=((x,y-1) in V) if wy==1 else ((x,y) in V)
            if px and py and not nx and not ny:
                fl^={(x if wx==1 else x-1, y if wy==1 else y-1)}
        E^=fl
        if not E: return t+1
    return None
for tau in (1,2,4,8):
    surv=[s for s in range(1,4*tau+6) if run(s,tau,160*tau) is None]
    print('tau',tau,'smallest surviving side after 160 tau rounds:',min(surv) if surv else None, 'surviving sides:',surv[:6])
