"""Checks the two-cell certificate of docs/research/noisy-gates/bcllsu06-upper-bound.md on random gates:
the weights, h q = sum of weighted vertices, Q_E >= 0 with trace 1, and the channel identity."""
import numpy as np, itertools
r2=np.sqrt(2); h=(2+r2)/4
I2=np.eye(2); X=np.array([[0,1],[1,0]]); Y=np.array([[0,-1j],[1j,0]]); Z=np.diag([1.,-1])
tau=[I2,-1j*X,-1j*Y,-1j*Z]
def Uq(q): return sum(q[j]*tau[j] for j in range(4))
def cert(u):
    # u unit, returns list of (weight, vertex) with sum weight*vertex = h*u
    a=np.abs(u); perm=np.argsort(-a); s=np.sign(u); s[s==0]=1
    w=a[perm]  # sorted
    if w[0]-w[1]-w[2]+w[3] <= 0:
        verts=[np.array([1,1,1,1])/2,np.array([1,1,1,-1])/2,np.array([1,1,0,0])/r2,np.array([1,0,1,0])/r2]
        c=[(w[1]+w[2]-w[0])+w[3],(w[1]+w[2]-w[0])-w[3],r2*(w[0]-w[2]),r2*(w[0]-w[1])]
    else:
        verts=[np.array([1,0,0,0]),np.array([1,1,1,1])/2,np.array([1,1,0,0])/r2,np.array([1,0,1,0])/r2]
        c=[w[0]-w[1]-w[2]+w[3],2*w[3],r2*(w[1]-w[3]),r2*(w[2]-w[3])]
    out=[]
    for ci,v in zip(c,verts):
        vv=np.zeros(4); vv[perm]=v; vv*=s
        out.append((h*ci,vv))
    return out
rng=np.random.default_rng(5); worst=0
for t in range(20000):
    q=rng.normal(size=4); q/=np.linalg.norm(q)
    C=cert(q)
    ws=[c for c,_ in C]; assert min(ws)>=-1e-12 and sum(ws)<=1+1e-12, (ws,sum(ws))
    assert np.allclose(sum(c*v for c,v in C),h*q)
    # rest weight on 0 = half v, half -v
    rest=1-sum(ws); C=C+[(rest/2,C[0][1]),(rest/2,-C[0][1])]
    M=sum(c*np.outer(v,v) for c,v in C)
    QE=(M-h*h*np.outer(q,q))/(1-h*h)
    ev=np.linalg.eigvalsh(QE); worst=min(worst,ev.min()); assert abs(np.trace(QE)-1)<1e-12
    # channel identity on random rho
    rho=rng.normal(size=(2,2))+1j*rng.normal(size=(2,2))
    U=Uq(q); lhs=h*h*U@rho@U.conj().T
    lhs+= (1-h*h)*sum(QE[j,l]*tau[j]@rho@tau[l].conj().T for j in range(4) for l in range(4))
    rhs=sum(c*Uq(v)@rho@Uq(v).conj().T for c,v in C)
    assert np.allclose(lhs,rhs)
print("ok; min eigenvalue of Q_E",worst, "p*=",1-h*h,(5-2*r2)/8)
