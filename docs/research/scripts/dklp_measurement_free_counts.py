"""Exact beta and kappa of the reduction in Section 3 of docs/research/surface-memory/dklp_measurement_free.md, for L = 3, 4, 5:
late faults are charged to the next round, and each sector is treated separately.  Counting only, not a proof."""
import os
src = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'dklp_measurement_free_check.py')).read().split('# cause sets')[0]
for LL in (3,4,5):
    ns={}; exec(src.replace('L, D = 3, 4',f'L, D = {LL}, 4'),ns)
    Q,STEPS,E1,E3,F,inc1,inc2,ctrl1,ctrl2=[ns[k] for k in ('Q','STEPS','E1','E3','F','inc1','inc2','ctrl1','ctrl2')]
    ed1={};ed2={};fw1={};fw2={}
    for l in E1:
        for f in inc1[l]: ed1.setdefault(f,set()).add(l)
    for l in E3:
        for f in inc2[l]: ed2.setdefault(f,set()).add(l)
    for f in F:
        for k in (0,1): fw1.setdefault(ctrl1(f,k),set()).add(f); fw2.setdefault(ctrl2(f,k),set()).add(f)
    best=0; cnt={}
    for sec in (1,2):
        an,ed,fw,oth,oinc=(('a',ed1,fw1,'b',inc2) if sec==1 else ('b',ed2,fw2,'a',inc1))
        base=0 if sec==1 else 11; H=7 if sec==1 else 6; first=8 if sec==1 else 7
        obase=11 if sec==1 else 0
        c={}
        for t,gs in enumerate(STEPS):
            for g,(k,qs) in enumerate(gs):
                eff=set()
                for kind,q in qs:
                    own = base<=t<base+11 if sec==1 else t>=11
                    m=t-base; om=t-obase
                    if kind=='d':
                        eff.add(('N',t>=base,q))
                        if own and m<=6: eff|={('M',l) for l in ed[q]}
                    elif kind==an and own:
                        if m<first: eff.add(('M',q))
                        else: eff|={('N',True,f) for f in fw[q]}
                    elif kind==oth and 0<=om<=6: eff|={('N',t>=base,f) for f in oinc[q]}
                best=max(best,len(eff))
                for e in eff: c[e]=c.get(e,0)+1
        # N faults split over two rounds: add the parts
        n={}
        for e,v in c.items(): n[(e[0],e[-1])]=n.get((e[0],e[-1]),0)+v
        print('L',LL,'sector',sec,'beta',best,'kappa N',max(v for e,v in n.items() if e[0]=='N'),'kappa M',max(v for e,v in n.items() if e[0]=='M'))
