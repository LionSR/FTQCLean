import numpy as np, itertools
I2=np.eye(2); X=np.array([[0,1],[1,0]]); Y=np.array([[0,-1j],[1j,0]]); Z=np.diag([1.,-1]); H=np.array([[1,1],[1,-1]])/np.sqrt(2); S=np.diag([1,1j])
PA=[I2,X,Y,Z]
def kron(*ms):
    M=np.array([[1.0+0j]])
    for m in ms: M=np.kron(M,m)
    return M
CN=np.eye(4)[[0,1,3,2]]
# qubit order: 0=A2 (A out), 1=B2 (B out), 2=A1 (A ref), 3=B1 (B ref)
phi=np.zeros(16)
for a in range(2):
    for b in range(2):
        v=np.zeros(16); idx=a*8+b*4+a*2+b; phi[idx]=1
phi/=2
psi=np.kron(CN,np.eye(4))@phi
J0=np.outer(psi,psi.conj())
def dep(rho,q,p):
    out=(1-p)*rho
    for P in PA:
        ops=[I2]*4; ops[q]=P; M=kron(*ops)
        out=out+p/4*M@rho@M.conj().T
    return out
def choi(p): return dep(dep(J0,0,p),1,p)
def embed(rx,ry,qx,qy):
    # rx on qubits qx (tuple of 2), ry on qy; return 16x16 in order 0..3
    M=np.kron(rx,ry).reshape([2]*8)
    order=list(qx)+list(qy)
    # M axes: out (order) then in (order); permute to standard
    inv=[order.index(i) for i in range(4)]
    M=M.transpose(inv+[4+i for i in inv])
    return M.reshape(16,16)
CUTS={'sep':((0,2),(1,3)),'swap':((2,1),(0,3)),'EB':((2,3),(0,1))}
def stab_states():
    gens=[kron(H,I2),kron(I2,H),kron(S,I2),kron(I2,S),CN]
    v0=np.zeros(4,complex); v0[0]=1
    states=[v0]; frontier=[v0]
    def key(v):
        i=np.argmax(np.abs(v)>1e-9); ph=v[i]/abs(v[i]); w=v/ph
        return tuple(np.round(w,6))
    seen={key(v0)}
    while frontier:
        nf=[]
        for v in frontier:
            for g in gens:
                w=g@v; k=key(w)
                if k not in seen: seen.add(k); states.append(w); nf.append(w)
        frontier=nf
    return states
