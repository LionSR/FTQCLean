import itertools, numpy as np
n=9
def P(s):  # string over IXYZ -> (x,z) bits
    x=[c in 'XY' for c in s]; z=[c in 'ZY' for c in s]; return np.array(x+z,dtype=np.uint8)
gens=[]
for b in range(3):
    for k in range(2):
        s=['I']*9; s[3*b+k]='Z'; s[3*b+k+1]='Z'; gens.append(''.join(s))
gens.append('XXXXXXIII'); gens.append('IIIXXXXXX')
Lx='ZZZZZZZZZ'; Lz='XXXXXXXXX'   # logical X = Z^9, logical Z = X^9 for Shor code
def wt(v,m): return int(np.sum(v[:m]|v[m:]))
def group(gs,m):
    vs=[P(g) for g in gs]; out=[]
    for c in itertools.product([0,1],repeat=len(vs)):
        v=np.zeros(2*m,dtype=np.uint8)
        for ci,g in zip(c,vs):
            if ci: v^=g
        out.append(v)
    return out
def enum(G,m):
    A=[0]*(m+1)
    for v in G: A[wt(v,m)]+=1
    return A
A=enum(group(gens,n),n); B=enum(group(gens+[Lx,Lz],n),n)
print("A_C",A); print("B_C",B)
# Bell state Psi on R + 9 qubits: stabilizer gens: I_R (x) g, X_R (x) Lbar_X, Z_R (x) Lbar_Z
g2=['I'+g for g in gens]+['X'+Lx,'Z'+Lz]
Ap=enum(group(g2,n+1),n+1); print("A'_Psi",Ap)
pred=[A[w] if w<=n else 0 for w in range(n+2)]
for w in range(1,n+2): pred[w]+= (B[w-1]-A[w-1])
print("x*A_C + y*(B_C-A_C):",pred, "match:",pred==Ap)
