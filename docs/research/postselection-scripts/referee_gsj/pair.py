from sim import *
nL=len(layers('S'))
names=['after T†/S†','after CX 1 0 ...','after CX 3 1 5 6 9 12','after CX 5 3 9 10','after CX 5 9','after MX5/RX5','after CX 5 9 (2)','after CX 5 3 9 10 (2)','after CX 3 1 5 6 9 12 (2)','after CX 1 0 ... (2)','after T/S','after MX partners']
for rot in ('S','T'):
    psi0,_=code_state(rot)
    print("==",rot)
    for k in range(-1,nL-1):
        out=run(rot,[(k,3,'X')],psi0); pa,F=accept_and_fid(rot,out,psi0)
        res=[]
        for k2 in range(k,nL):
            out2=run(rot,[(k,3,'X'),(k2,7,'X')],psi0); pa2,F2=accept_and_fid(rot,out2,psi0)
            res.append((k2,round(pa2,4),None if F2 is None else round(F2,4)))
        print(f"X3 {names[k] if k>=0 else 'before check'}: alone acc={round(pa,4)}; +X7 at k2:", [r for r in res if r[1]>1e-9])
