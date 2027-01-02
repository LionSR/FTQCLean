import sys; sys.path.insert(0, '.')
from emit import *
spec = dict(id='stab_11_1_5', ns='Zoo.Dodecacode1115', title='The `[[11, 1, 5]]` code', n=11,
  gens=['XIIIIZZZIXX','IXIIIZZYZIY','IIXIIZZXXZI','IIIXIZYIXXY','IIIIXZXIZZX','IIZIIXYIYZZ','IZZIIIXZIXZ','IZIIZIZXXIZ','ZZZIZIIZXZX','IZIZIIZIZXX'],
  gsrc='g', doc='d', zoo=(1,5))
t, info = emit_stab(spec)
print(t); print(info)
