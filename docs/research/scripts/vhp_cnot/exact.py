import numpy as np, itertools, sympy as sp
# Lean labeling: bits t=(t0,t1,t2,t3): 0=ref ctrl, 1=ref tgt, 2=out ctrl, 3=out tgt
B=list(itertools.product([0,1],repeat=4)); idx={b:i for i,b in enumerate(B)}
def vec(f): return sp.Matrix([f(b) for b in B])
psiz=vec(lambda t: 1 if (t[2]==t[0] and t[3]==(t[1]+t[0])%2) else 0)
def mat(f): return sp.Matrix(16,16,lambda i,j: f(B[i],B[j]))
gz=mat(lambda t,s: ((-1)**(s[0]+s[2])) if tuple((s[k]+e)%2 for k,e in enumerate((0,1,0,1)))==t else 0)
assert gz*psiz==psiz
W4=sp.eye(16)+gz-psiz*psiz.T
CUTS={'sep':((0,2),(1,3)),'swap':((0,3),(1,2)),'EB':((0,1),(2,3))}
def mix(t,s,Y): return tuple(s[k] if k in Y else t[k] for k in range(4))
def Gam(M,Y): return mat(lambda t,s: M[idx[mix(t,s,Y)],idx[mix(s,t,Y)]])
def ldl_psd(M):
    # exact check PSD via eigen decomposition over rationals: use LDL with pivoting fallback
    try:
        L,D=M.LDLdecomposition(hermitian=True)
    except Exception as e:
        return None
    return L,D
for name,(Xq,Yq) in CUTS.items():
    WG=Gam(W4,Yq)
    ev=WG.eigenvals(); print(name,"W^Gamma eigen",ev)
def pauli_real(xs,zs):
    # real signed perm X^x Z^z on 4 qubits (bit k)
    return mat(lambda t,s: ((-1)**sum(zs[k]*s[k] for k in range(4))) if tuple((s[k]+xs[k])%2 for k in range(4))==t else 0)
def psd_eigs(M):
    return all(v>=0 for v in M.eigenvals().keys())
cert={}
for name,(Xq,Yq) in CUTS.items():
    if name=='sep':
        cert[name]=(None,Gam(W4,Yq)); continue
    found=None
    for xs in itertools.product([0,1],repeat=4):
        for zs in itertools.product([0,1],repeat=4):
            phi=pauli_real(xs,zs)*psiz
            P=phi*phi.T
            Q=Gam(W4-P,Yq)
            if psd_eigs(Q): found=(phi,Q); break
        if found: break
    print(name,"phi",list(found[0]) if found else None)
    cert[name]=found
for name,(phi,Q) in cert.items():
    print(name)
    for val,mult,vs in Q.eigenvects():
        if val!=0: print("  eig",val,mult,[list(v) for v in vs])
