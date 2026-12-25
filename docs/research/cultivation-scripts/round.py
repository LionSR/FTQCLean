import os  # read sibling scripts from this folder
if "__file__" in globals(): os.chdir(os.path.dirname(os.path.abspath(__file__)))
# Effective model of one check of M (comb, path of parities) on the magic state, then the ideal
# projection onto the code. Faults: a cut (suffix P of the serpentine order: 1 growth fault + R masks),
# a sign flip s of the cat (1 fault), Pauli errors on data before (Wb) and after (Wa) the coupling.
# State: O_a (E_P + s E_Pc) O_b psi. Harmful iff <perp| state> != 0 for some Paulis.
import sys, itertools, numpy as np
exec(open('exact.py').read().split("def harmful_with")[0].replace("k=int(sys.argv[1]); wmax=int(sys.argv[2])","k=int(sys.argv[1]); wmax=0"))
extra=int(sys.argv[2])   # faults beyond the cut
I2=np.eye(2); Xm=np.array([[0,1],[1,0]]); Zm=np.diag([1,-1]); Ym=1j*Xm@Zm
paulis=[Xm,Ym,Zm]
def pt(u,v,W):
    rest=[q for q in range(n) if q not in W]
    U=np.transpose(u.reshape([2]*n),list(W)+rest).reshape(2**len(W),-1)
    V=np.transpose(v.reshape([2]*n),list(W)+rest).reshape(2**len(W),-1)
    return np.abs(U@V.conj().T).max()>1e-9
found=[]
TS=[int(x) for x in sys.argv[3].split(",")] if len(sys.argv)>3 else range(1,n)
for t in TS:
    P=np.zeros(n,dtype=np.uint8); P[order[t:]]=1; Pc=1-P
    def E(v,s): return applyE(v,P)+s*applyE(v,Pc)
    for s in (1,-1):
        budget=extra-(1 if s==-1 else 0)
        if budget<0: continue
        # errors after only: |Wa| <= budget
        u=E(psi,s)
        for w in range(budget+1):
            for W in itertools.combinations(range(n),w):
                if pt(u,perp,W): found.append((t,s,'after',W))
        # errors before only: <perp|E sigma_b psi> = <E^dag perp | sigma_b psi>; E hermitian here
        v=E(perp,s)
        for w in range(1,budget+1):
            for W in itertools.combinations(range(n),w):
                if pt(psi,v,W): found.append((t,s,'before',W))
        # one before and one after
        if budget>=2:
            uP=applyE(psi,P); uPc=applyE(psi,Pc)
            for qb in range(n):
                Fq=F(qb)
                for Pb in paulis:
                    A=Fq@Pb@Fq   # F sigma F, F hermitian and F^2 = 1
                    a1=A if P[qb] else Pb; a2=A if Pc[qb] else Pb
                    u2=apply1(uP,qb,a1)+s*apply1(uPc,qb,a2)
                    for qa in range(n):
                        if pt(u2,perp,(qa,)): found.append((t,s,'both',(qb,qa)))
    print("cut",t,"harmful configurations so far",len(found),flush=True)
print("k",k,"extra faults",extra,"harmful found:",found[:5])
