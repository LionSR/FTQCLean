import numpy as np
from scipy.linalg import expm
from functools import reduce
rng=np.random.default_rng(1)
I2=np.eye(2);X=np.array([[0,1],[1,0]]);Z=np.diag([1,-1]);Hd=np.array([[1,1],[1,-1]])/np.sqrt(2)
def apply1(psi,U,q,N):
    psi=psi.reshape([2]*N); psi=np.moveaxis(np.tensordot(U,psi,axes=([1],[q])),0,q); return psi.reshape(-1)
def apply2(psi,U,a,b,N):
    psi=psi.reshape([2]*N); U4=U.reshape(2,2,2,2)
    psi=np.tensordot(U4,psi,axes=([2,3],[a,b])); psi=np.moveaxis(psi,[0,1],[a,b]); return psi.reshape(-1)
CNOT=np.array([[1,0,0,0],[0,1,0,0],[0,0,0,1],[0,0,1,0]],dtype=complex)
def pauli_op(psi,P,sup,N):
    for j in sup: psi=apply1(psi,P,j,N)
    return psi
def proj0(psi,q,N):
    psi=psi.reshape([2]*N).copy(); idx=[slice(None)]*N; idx[q]=1; psi[tuple(idx)]=0; return psi.reshape(-1)
class Code:
    def __init__(s,n,stabs,xlogs,zlogs): s.n=n;s.stabs=stabs;s.xl=xlogs;s.zl=zlogs
    def logical_basis(s):
        N=s.n+1; k=len(s.xl); vecs=[]
        base=np.zeros(2**N,complex); base[0]=1
        for (t,sup) in s.stabs:
            if t=='X': base=(base+pauli_op(base,X,sup,N))/2
        base/=np.linalg.norm(base)
        for m in range(2**k):
            v=base.copy()
            for i in range(k):
                if m>>i&1: v=pauli_op(v,X,s.xl[i],N)
            vecs.append(v)
        return vecs
def run_round(psi,code,errs,N,R=1):
    a=code.n; g=0
    for _ in range(R):
        for (t,sup) in code.stabs:
            if t=='X': psi=apply1(psi,Hd,a,N)
            for j in sup:
                if t=='Z': psi=apply2(psi,CNOT,j,a,N); psi=apply2(psi,errs[g%len(errs)],j,a,N)
                else: psi=apply2(psi,CNOT,a,j,N); psi=apply2(psi,errs[g%len(errs)],a,j,N)
                g+=1
            if t=='X': psi=apply1(psi,Hd,a,N)
            psi=proj0(psi,a,N)
    return psi
def herm(p):
    A=(p[:16].reshape(4,4)+1j*p[16:32].reshape(4,4)) if len(p)==32 else None
    H=(A+A.conj().T)/2; return H/np.linalg.norm(H,2)
def bias(code,errs,R=1):
    N=code.n+1; V=np.array([run_round(v,code,errs,N,R) for v in code.logical_basis()]).T
    M=V.conj().T@V; ev=np.linalg.eigvalsh(M); return (ev[-1]-ev[0])/(ev[-1]+ev[0]), ev
steane=Code(7,[('Z',[3,4,5,6]),('Z',[1,2,5,6]),('Z',[0,2,4,6]),('X',[3,4,5,6]),('X',[1,2,5,6]),('X',[0,2,4,6])],[[0,1,2,3,4,5,6]],[[0,1,2,3,4,5,6]])
c422=Code(4,[('Z',[0,1,2,3]),('X',[0,1,2,3])],[[0,1],[0,2]],[[0,2],[0,1]])
rep3=Code(3,[('Z',[0,1]),('Z',[1,2])],[[0,1,2]],[[0]])
