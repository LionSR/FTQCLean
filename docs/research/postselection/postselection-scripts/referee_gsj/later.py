from sim import *
for rot in ('T','S'):
    psi0,M=code_state(rot)
    out=run(rot,[(5,3,'X'),(10,7,'X')],psi0)   # X3 after MX5/RX5 layer (inside window), X7 after re-rotation
    psi=out
    for pl in PLAQ:
        psi=proj_pauli(psi,{q:'X' for q in pl}); psi=proj_pauli(psi,{q:'Z' for q in pl})
    pa=np.vdot(psi,psi).real
    print(rot,"accept after stabilizers",round(pa,6))
    if pa<1e-12: continue
    F=abs(np.vdot(psi0,psi))**2/pa
    # ideal later logical check: project onto +1 eigenspace of M (= U X^7 U^dag), as a d=5 double-cat check would
    psi2=(psi+M(psi))/2; pa2=np.vdot(psi2,psi2).real
    F2=abs(np.vdot(psi0,psi2))**2/pa2
    print(rot,"fidelity",round(F,6)," then ideal H_XY check: pass prob",round(pa2/pa,6),"fidelity after pass",round(F2,6))
    # propagation check: X3 alone in window -> which Pauli on data before re-rotation? compare with X0 X3
    o1=run(rot,[(5,3,'X')],psi0); ref=run(rot,[],psi0)
    # undo final rotation effect: compare o1 with U X0 X3 U^dag applied to ref
    U={'S':S,'T':T}[rot]; cand=ref
    for q in (0,3): cand=ap1(cand,U@X@U.conj().T,q)
    print(rot,"X3 in window == (U X U^dag)_0 (U X U^dag)_3 on output:", np.allclose(o1,cand))
