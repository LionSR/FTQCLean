import numpy as np, itertools
q=[0,3,6,8,10,12,13]; idx={v:i for i,v in enumerate(q)}
plaq=[{0,3,6,10},{3,6,8,12},{6,10,12,13}]
I=np.eye(2);X=np.array([[0,1],[1,0]]);Z=np.diag([1,-1]);Y=1j*X@Z
T=np.diag([1,np.exp(1j*np.pi/4)])
def kron(ops):
    M=np.array([[1]]);
    for o in ops: M=np.kron(M,o)
    return M
def on(pauli_by_qubit):
    return kron([pauli_by_qubit.get(v,I) for v in q])
stabs=[on({v:X for v in P}) for P in plaq]+[on({v:Z for v in P}) for P in plaq]
Pi=np.eye(128)
for S in stabs: Pi=Pi@(np.eye(128)+S)/2
# code basis
w,v=np.linalg.eigh(Pi); C=v[:,w>0.5]; print("code dim",C.shape[1])
Xb=C.conj().T@on({u:X for u in q})@C; Zb=C.conj().T@on({u:Z for u in q})@C
def logical(O): return C.conj().T@O@C
A=[3,10,12];B=[0,6,8,13]
U_lean=kron([T]*7)                       # T on all
U_pap=kron([T if v in A else T.conj().T for v in q])   # paper first layer: T on A, Tdag on B
for name,U in (("lean",U_lean),("paper",U_pap)):
    # measured operator: U^dag X^7 U (check of X after first layer U)
    M=U.conj().T@on({u:X for u in q})@U
    L=logical(M); 
    print(name,"logical of measured op:\n",np.round(L,3), " leaks out of code:", np.round(np.linalg.norm(M@C - C@L),3))
