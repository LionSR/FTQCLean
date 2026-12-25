import fowler_weighted as fw
from fractions import Fraction as F
# basis X, worst case over positions: the (1,1,0)-type diagonal takes 22/15 (closed sides)
fw.D.clear()
for d, r in {(0,0,1):F(72,15),(1,0,0):F(72,15),(0,1,0):F(48,15),(1,1,0):F(22,15),
             (1,1,-1):F(8,15),(1,0,1):F(8,15)}.items():
    fw.D.append((d, float(r))); fw.D.append((tuple(-x for x in d), float(r)))
for k in [1, 3, 4]:
    print(f"basis X (sides worst case) k={k}: weighted MWPM threshold > "
          f"{fw.threshold('weighted', k):.3e}", flush=True)
