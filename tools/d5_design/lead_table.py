# Coset-leader table of the [[17,1,5]] color code for FTQCLean/FT/Tower/Codes/D5/Code.lean (leadTbl):
# index = syndrome bits (face f -> bit f), entry = mask of a least-weight word with that syndrome
# (weight <= 2 whenever an error of weight <= 2 has that syndrome; bit i = qubit i).
# Writes tbl.txt in the Lean list layout.
import itertools
F=[[0,1,2,3,4,5,6,7],[8,9,10,11],[0,7,8,9],[1,2,12,13],[3,4,14,15],[2,3,12,14],[6,7,9,10],[4,5,15,16]]
def syn(m): return sum((bin(m & sum(1<<q for q in f)).count('1')&1)<<i for i,f in enumerate(F))
T=[None]*256
errs=[0]+[1<<i for i in range(17)]+[(1<<i)|(1<<j) for i in range(17) for j in range(i+1,17)]
for e in errs:
    s=syn(e)
    if T[s] is None: T[s]=e
    else: assert (bin(T[s]).count('1')-bin(e).count('1'))%2==0
# every other syndrome (H has full rank 8): a word of least weight with that syndrome, so the
# table is a syndrome decoder (matching) for every syndrome
for w in range(3, 18):
    if all(x is not None for x in T): break

    for c in itertools.combinations(range(17), w):
        e = sum(1 << q for q in c); s = syn(e)
        if T[s] is None: T[s] = e
assert all(x is not None for x in T)
print(sum(1 for x in T if x), 'nonzero entries')
s=', '.join(map(str,T))
# wrap at ~90
out=[];line='  ['
for tok in s.split(', '):
    if len(line)+len(tok)+2>95: out.append(line.rstrip()); line='   '
    line+=tok+', '
out.append(line[:-2]+']')
open('tbl.txt','w').write('\n'.join(out)+'\n')
