import numpy as np, itertools
NQ=13; DATA=[0,3,5,7,8,10,11]; ANC=[12,9,4,2,6,1]
I2=np.eye(2); X=np.array([[0,1],[1,0]],complex); Y=np.array([[0,-1j],[1j,0]]); Z=np.diag([1,-1]).astype(complex)
S=np.diag([1,1j]); T=np.diag([1,np.exp(1j*np.pi/4)])
P1={'X':X,'Y':Y,'Z':Z}
def ap1(psi,U,q):
    psi=np.tensordot(U,psi,axes=([1],[q])); return np.moveaxis(psi,0,q)
def cx(psi,c,t):
    psi=psi.copy(); idx=[slice(None)]*NQ; idx[c]=1
    sub=psi[tuple(idx)]; tt=t if t<c else t-1
    psi[tuple(idx)]=np.flip(sub,axis=tt); return psi
def proj_pauli(psi,ops,sign=+1):
    # project onto sign-eigenspace of product of paulis ops: dict q->'X'/'Y'/'Z'
    phi=psi
    for q,p in ops.items(): phi=ap1(phi,P1[p],q)
    return (psi+sign*phi)/2
def expval(psi,ops):
    phi=psi
    for q,p in ops.items(): phi=ap1(phi,P1[p],q)
    return np.vdot(psi,phi)
PLAQ=[[8,0,3,5],[3,5,10,7],[11,8,5,10]]
# circuit as list of layers between TICKs; each layer list of ops
def layers(rot):  # rot='S' or 'T'
    Ud = {'S':S.conj().T,'T':T.conj().T}[rot]; U={'S':S,'T':T}[rot]
    L=[]
    L.append([('U',q,Ud) for q in DATA])                       # S_DAG / T_DAG
    L.append([('CX',c,t) for c,t in [(1,0),(9,8),(6,7),(4,5),(2,3),(12,11)]])
    L.append([('CX',c,t) for c,t in [(3,1),(5,6),(9,12)]])
    L.append([('CX',c,t) for c,t in [(5,3),(9,10)]])
    L.append([('CX',5,9)])
    L.append([('MX5',)])                                        # MX 5 (postselect +1), then RX 5
    L.append([('CX',5,9)])
    L.append([('CX',c,t) for c,t in [(5,3),(9,10)]])
    L.append([('CX',c,t) for c,t in [(3,1),(5,6),(9,12)]])
    L.append([('CX',c,t) for c,t in [(1,0),(9,8),(6,7),(12,11),(4,5),(2,3)]])
    L.append([('U',q,U) for q in [5,10,11,8,7,3,0]])           # S / T
    L.append([('MXANC',)])
    return L
def code_state(rot):
    # 7-qubit color code on DATA, input = +1 eigenstate of M = U X^7 U^dag restricted to code
    psi=np.zeros([2]*NQ,complex); psi[(0,)*NQ]=1
    for q in ANC: psi=ap1(psi,np.array([[1,1],[1,-1]])/np.sqrt(2),q)
    # |0bar>: project |0..0> onto X-stabilizers
    for pl in PLAQ: psi=proj_pauli(psi,{q:'X' for q in pl})
    psi/=np.linalg.norm(psi); zero=psi
    one=psi
    for q in DATA: one=ap1(one,X,q)
    U={'S':S,'T':T}[rot]
    def Mop(v):
        for q in DATA: v=ap1(v,U.conj().T,q)
        for q in DATA: v=ap1(v,X,q)
        for q in DATA: v=ap1(v,U,q)
        return v
    B=[zero,one]; Mm=np.array([[np.vdot(a,Mop(b)) for b in B] for a in B])
    w,V=np.linalg.eigh((Mm+Mm.conj().T)/2)
    print(rot,"logical M restricted eigenvalues",np.round(w,6), "hermitian check",np.allclose(Mm,Mm.conj().T))
    v=V[:,np.argmax(w)]
    st=v[0]*zero+v[1]*one; return st/np.linalg.norm(st), Mop
def run(rot,faults,psi0):
    # faults: list of (layer_index_after, qubit, pauli) applied after that layer (index -1 = before first)
    psi=psi0.copy()
    for (k,q,p) in faults:
        if k==-1: psi=ap1(psi,P1[p],q)
    for k,lay in enumerate(layers(rot)):
        for op in lay:
            if op[0]=='U': psi=ap1(psi,op[2],op[1])
            elif op[0]=='CX': psi=cx(psi,op[1],op[2])
            elif op[0]=='MX5': psi=proj_pauli(psi,{5:'X'},+1)
            elif op[0]=='MXANC':
                for q in ANC: psi=proj_pauli(psi,{q:'X'},+1)
        for (kk,q,p) in faults:
            if kk==k: psi=ap1(psi,P1[p],q)
    return psi
def accept_and_fid(rot,psi_out,psi_in,final_stab=True):
    psi=psi_out
    if final_stab:
        for pl in PLAQ:
            psi=proj_pauli(psi,{q:'X' for q in pl}); psi=proj_pauli(psi,{q:'Z' for q in pl})
    pacc=np.vdot(psi,psi).real
    if pacc<1e-12: return pacc,None
    F=abs(np.vdot(psi_in,psi))**2/pacc
    return pacc,F
if __name__=="__main__":
    for rot in ('S','T'):
        psi0,M=code_state(rot)
        out=run(rot,[],psi0); pa,F=accept_and_fid(rot,out,psi0)
        print(rot,"noiseless: accept",round(pa,9),"fidelity",None if F is None else round(F,9))
