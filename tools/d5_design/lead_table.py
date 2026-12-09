# Coset-leader table of the [[17,1,5]] color code for FTQCLean/FT/Tower/D5/Code.lean (leadTbl):
# index = syndrome bits (face f -> bit f), entry = mask of an error of weight <= 2 (bit i = qubit i).
# Writes tbl.txt in the Lean list layout.
F=[[0,1,2,3,4,5,6,7],[8,9,10,11],[0,7,8,9],[1,2,12,13],[3,4,14,15],[2,3,12,14],[6,7,9,10],[4,5,15,16]]
def syn(m): return sum((bin(m & sum(1<<q for q in f)).count('1')&1)<<i for i,f in enumerate(F))
T=[None]*256
errs=[0]+[1<<i for i in range(17)]+[(1<<i)|(1<<j) for i in range(17) for j in range(i+1,17)]
for e in errs:
    s=syn(e)
    if T[s] is None: T[s]=e
    else: assert (bin(T[s]).count('1')-bin(e).count('1'))%2==0
T=[x or 0 for x in T]
print(sum(1 for x in T if x), 'filled')
s=', '.join(map(str,T))
# wrap at ~90
out=[];line='  ['
for tok in s.split(', '):
    if len(line)+len(tok)+2>95: out.append(line.rstrip()); line='   '
    line+=tok+', '
out.append(line[:-2]+']')
open('tbl.txt','w').write('\n'.join(out)+'\n')
