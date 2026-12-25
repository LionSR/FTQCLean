import itertools, numpy as np, gsj_d3_check as h
z0, z1, gens = h.code_states()
def restrict(c):
    c = c.reshape([2]*h.N); idx=[slice(None)]*h.N
    for p in h.PARTNERS: idx[p]=0
    return c[tuple(idx)].reshape(-1)
def data_part(psi):
    psi = psi.reshape([2]*h.N); plus=np.array([1,1])/np.sqrt(2)
    for p in sorted(h.PARTNERS, reverse=True):
        psi = np.tensordot(psi, plus.conj(), axes=([p],[0]))
    return psi.reshape(-1)
c0, c1 = restrict(z0), restrict(z1)
for name, G in [('T', np.diag([1, np.exp(1j*np.pi/4)])), ('S', np.diag([1, 1j]))]:
    k1 = G @ h.X @ G.conj().T
    def applyK(psi):
        for q in h.DATA: psi = h.apply1(psi, k1, q)
        return psi
    B = np.stack([z0, z1], axis=1)
    Kc = B.conj().T @ np.stack([applyK(z0), applyK(z1)], axis=1)
    w, v = np.linalg.eig(Kc); j = int(np.argmin(abs(w-1))); m = B @ v[:, j]; m/=np.linalg.norm(m)
    mm = restrict(m)
    psi0 = h.plus_partners(m); L = h.circuit(G)
    out = h.run(L, psi0, {2: [{3: h.X}]})
    d = data_part(out)
    worst = (0, None)
    for k in range(7):
        for Pn in 'XYZ':
            dd = d.reshape([2]*7)
            dd = np.moveaxis(np.tensordot(h.PAULI[Pn], dd, axes=([1],[k])), 0, k).reshape(-1)
            a0, a1 = np.vdot(c0, dd), np.vdot(c1, dd)
            comp = a0*c0 + a1*c1
            good = np.vdot(mm, comp)
            wrong = np.linalg.norm(comp - good*mm)
            if wrong > worst[0]: worst = (wrong, (Pn, h.DATA[k], abs(good)))
    print(name, 'fault X3 after layer 2, then one Pauli on a data qubit after the check:',
          'largest accepted wrong-logical amplitude', worst)
