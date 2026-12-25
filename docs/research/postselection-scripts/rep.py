import sys; sys.path.insert(0,'.')
from sim import *
# explicit error after each CNOT(data->anc): exp(-i th |0><0|_data (x) Y_anc)
Y=np.array([[0,-1j],[1j,0]]); P0=np.diag([1,0])
for d in [3,5,7]:
    code=Code(d,[('Z',[i,i+1]) for i in range(d-1)],[list(range(d))],[[0]])
    for th in [0.02,0.04]:
        U=expm(-1j*th*np.kron(P0,Y)); dev=np.linalg.norm(U-np.eye(4),2)
        b,ev=bias(code,[U]); print(d,th,'dev',round(dev,4),'P(acc|0)/P(acc|1) per round',ev[0]/ev[-1], 'cos^(2(d-1))(2th)',np.cos(2*th)**(2*(d-1)))
