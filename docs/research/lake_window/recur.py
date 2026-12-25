# Exact v = inf schedule of the window family from the recurrence (no simulation), k >= 2.
#   L_0 = 3, G_j = max(1, round(alpha_{j mod 2} L_j)), L_{j+1} = 2 L_j + G_j.
#   Phase k (units O_{2k}, span S_k = L_{2k} - 2 a_k, group A g B h C g D with g = G_{2k} + 2a_k,
#   h = G_{2k+1} + 2a_k):  a_{k+1} = t_{k+1} = a_k + ceil(g/2);  base a_2 = t_2 = 4 (direct check).
# Checks: (I1) g < S_k, h < S_k;  (I2) G_j + 2a_k > S_k for j >= 2k+2;  (I3) ceil(h/2) <= ceil(g/2);
# turn margins mu_g, mu_h = (S_k - 2 S_{k-1} - D)/D for D = g, h.
import math
al = (0.26, 0.08); L = [3]; G = []
for j in range(90):
    G.append(max(1, int(round(al[j % 2]*L[j])))); L.append(2*L[j] + G[j])
a = {2: 4}; S = {}
worst = {}
for k in range(2, 40):
    S[k] = L[2*k] - 2*a[k]; g = G[2*k] + 2*a[k]; h = G[2*k+1] + 2*a[k]
    a[k+1] = a[k] + (g + 1)//2
    I1 = (S[k]-max(g, h))/S[k]; I2 = (min(G[2*k+2], G[2*k+3]) + 2*a[k] - S[k])/S[k]; I3 = (h+1)//2 <= (g+1)//2
    row = dict(I1=I1, I2=I2, I3=I3)
    if k >= 3:
        Sp = L[2*k-2] - 2*a[k-1]
        row['mu_g'] = (S[k]-2*Sp-g)/g; row['mu_h'] = (S[k]-2*Sp-h)/h
    if k < 8 or k % 8 == 0:
        print(k, 'L', L[2*k], 'a', a[k], 'S', S[k], 'g', g, 'h', h, {x: (round(y, 4) if not isinstance(y, bool) else y) for x, y in row.items()})
    for x, y in row.items():
        if not isinstance(y, bool): worst[x] = min(worst.get(x, 9), y)
        elif not y: print('I3 fails at', k)
print('min over k = 2..39:', {x: round(y, 4) for x, y in worst.items()})
print('a_k/L_2k ->', a[39]/L[78], ' L_{2k+2}/L_{2k} ->', L[78]/L[76], ' exponent', math.log(L[78]/L[76])/math.log(4))
print('T = L_l/2: check against simulation l = 9, 11:', L[9]//2, L[11]//2)
