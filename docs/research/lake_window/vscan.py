# Asymptotic constants of the two-copy family for gap ratios (al0, al1), and the v0 they imply
# under the review's conditions (units L = L_{2k}; continuous recurrence, rounding ignored):
#   lam0 = 2 + al0, lam1 = 2 + al1, Lam = lam0*lam1; r = a/L fixed point r = (2r + al0/2)/Lam
#   S = 1 - 2r, g = al0 + 2r, h = al1*lam0 + 2r; primes = previous phase, divided by Lam.
#   omega: offset per unit L, w = omega L/(v-1), omega = (2(S'+g') + 2g)/(Lam - 1)  (offsets of earlier phases, in units of L_{2k})
#   (A) dark h'-window: (g'-h')/2 >= (S' + g' + 2 omega)/(v-1)
#   (C) criterion: (S - S') - (S' + g') - g >= (4g + 2(S'+g') + 6 omega)/(v-1)
#   (B) certified recessor (j = 2k+2): (G_{2k+2} + 2r) - (S + g) >= (3(G_{2k+2}+2r) + 4 omega)/(v-1)
#   I2 (j = 2k+3) > 0, I1, exponent log(Lam)/log 4.
import math, sys
def consts(a0, a1):
    l0, l1 = 2 + a0, 2 + a1; Lam = l0*l1; r = (a0/2)/(Lam - 2)
    S = 1 - 2*r; g = a0 + 2*r; h = a1*l0 + 2*r
    Sp, gp, hp = S/Lam, g/Lam, h/Lam
    om = (2*(Sp + gp) + 2*g)/(Lam - 1)
    G2 = a0*Lam; G3 = a1*l0*Lam
    vA = 1 + (Sp + gp + 2*om)/((gp - hp)/2) if gp > hp else math.inf
    mC = (S - Sp) - (Sp + gp) - g
    vC = 1 + (4*g + 2*(Sp + gp) + 6*om)/mC if mC > 0 else math.inf
    mB = (G2 + 2*r) - (S + g)
    vB = 1 + (3*(G2 + 2*r) + 4*om)/mB if mB > 0 else math.inf
    I1 = S - max(g, h); I2 = G3 + 2*r - S
    return dict(exp=math.log(Lam)/math.log(4), I1=I1, I2=I2, mC=mC, vA=vA, vB=vB, vC=vC, v0=max(vA, vB, vC))
rows = []
for a0 in [0.2 + 0.02*i for i in range(16)]:
    for a1 in [0.0 + 0.01*j for j in range(13)]:
        c = consts(a0, a1)
        if c['I1'] > 0 and c['I2'] > 0 and c['exp'] > 1.02: rows.append((c['v0'], a0, a1, c))
rows.sort()
for v0, a0, a1, c in rows[:12]: print(round(a0, 2), round(a1, 2), {k: round(x, 3) for k, x in c.items()})
print('current (0.26, 0.08):', {k: round(x, 3) for k, x in consts(0.26, 0.08).items()})
