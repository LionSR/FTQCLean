import numpy as np, itertools
exec(open("stabilizer_symmetries.py").read().split('for n in (1,2):')[0])
C2=cliff(2); P2=paulis(2)
H0=np.array([np.cos(np.pi/8),np.sin(np.pi/8)])
def ghz(a,b,n=3,phase=1):
    return kron(*[a.reshape(2,1)]*n).flatten()+phase*kron(*[b.reshape(2,1)]*n).flatten()
fams={}
for ph in [1,-1,1j,-1j,np.exp(2j*np.pi/3),np.exp(-2j*np.pi/3)]:
    fams[f"GHZ_T ph={np.round(ph,3)}"]=ghz(T0,T1,3,ph)
    fams[f"GHZ_T2 ph={np.round(ph,3)}"]=ghz(T0,T1,2,ph)
fams["T0T1-T1T0"]=ghz(T0,T1,2,0)*0+ (np.kron(T0,T1)-np.kron(T1,T0))
fams["H-GHZ (control)"]=ghz(H0,np.array([-np.sin(np.pi/8),np.cos(np.pi/8)]),3,1)
for name,phi in fams.items():
    phi=phi/np.linalg.norm(phi); ns=int(np.log2(len(phi)))
    for cat_name,cat in [("T0",T0),("H0",H0)]:
        Phi=np.kron(phi,cat); n=ns+1
        hits=0
        for lab,M2 in P2:
            M=kron(np.eye(2**(ns-1)),M2)   # acts on last system qubit and catalyst
            bp=(np.eye(2**n)+M)@Phi; bm=(np.eye(2**n)-M)@Phi
            if np.linalg.norm(bp)<1e-9 or np.linalg.norm(bm)<1e-9: continue
            bm/=np.linalg.norm(bm); bp/=np.linalg.norm(bp)
            for K in C2:
                KK=kron(np.eye(2**(ns-1)),K)
                if abs(abs(np.vdot(bm,KK@bp))-1)<1e-8: hits+=1; break
        print(f"{name:28s} catalyst {cat_name}: measurements with deterministic correction: {hits}")
print("---- labels")
for name in ["GHZ_T ph=1","T0T1-T1T0","H-GHZ (control)"]:
    phi=fams[name]; phi=phi/np.linalg.norm(phi); ns=int(np.log2(len(phi)))
    for cat_name,cat in [("T0",T0),("H0",H0)]:
        Phi=np.kron(phi,cat); n=ns+1; labs=[]
        for lab,M2 in P2:
            M=kron(np.eye(2**(ns-1)),M2); bp=(np.eye(2**n)+M)@Phi; bm=(np.eye(2**n)-M)@Phi
            if np.linalg.norm(bp)<1e-9 or np.linalg.norm(bm)<1e-9: continue
            bm/=np.linalg.norm(bm); bp/=np.linalg.norm(bp)
            if any(abs(abs(np.vdot(bm,kron(np.eye(2**(ns-1)),K)@bp))-1)<1e-8 for K in C2): labs.append("".join(lab))
        print(name,cat_name,labs)
