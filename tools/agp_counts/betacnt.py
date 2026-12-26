"""The count of tcount.py split by the types of locations of the paper (its matrix beta), after
the three rules of the paper (Section 8.3), with the number of pairs that each rule removes.
Usage: python3 -I betacnt.py DIR A."""
import sys
exec(open(__file__.rsplit('/', 1)[0] + '/tcount.py').read().split('import time')[0])
# types: 1 rest (gate), 2 rest (meas), 3 prep0, 4 prep+, 5 measX, 6 measZ, 7 CNOT, 8 T
PLUS = (0, 1, 3)
def enc_type(e, plus_flip):
    if e < 7: return 4 if ((e in PLUS) ^ plus_flip) else 3
    return 1 if e in (13, 17) else 7          # encL: 7 preps, CNOT 0..5, rest0, CNOT 6..8, rest1
def ec_type(u):  # library half h; the figure uses the dual (swap 3<->4, 5<->6)
    h, k = divmod(u, 71)
    if k < 57:
        if k < 18: t = enc_type(k, bool(h))
        elif k < 36: t = enc_type(k - 18, bool(h))
        elif k < 43: t = 7
        elif k < 50: t = 6 if h == 0 else 5   # verifier measurement
        else: t = 2
    elif k < 64: t = 7
    else: t = 5 if h == 0 else 6              # syndrome measurement
    return {3: 4, 4: 3, 5: 6, 6: 5}.get(t, t)
CATT = ([4, 3, 7] + [3, 3, 7, 7] + [3, 3, 7, 7, 1, 1] + [3, 3, 7, 7, 1, 1, 1, 1] + [7] + [1]*6 + [6] + [2]*7)
def typ(n):
    k, i = n
    if k == 'enc': return enc_type(i, False)
    if k.startswith('cat'): return CATT[i]
    if k[0] == 'T': return 8
    if k.startswith('cn'): return 7
    if k.startswith('cm'): return 5
    if k.startswith('ec'): return ec_type(i)
    return 2
FIRST = {'enc', 'cat1', 'T1', 'cn1', 'cm1', 'Td1', 'ec1'}
def rules(a, b):
    """The rules of the paper that make the pair of locations benign."""
    ka, kb = a[0], b[0]
    r = set()
    if ka in FIRST and kb in FIRST: r.add('first half')
    if ka[0] == 'T' or kb[0] == 'T': r.add('T or T-dagger')
    if (ka == 'ec2') != (kb == 'ec2') and 'rest' not in (ka, kb): r.add('one in the second EC')
    return r
crit = sys.argv[2]
beta = {}; tot = 0; full = 0; removed = {}
for i in range(len(locs)):
    for j in range(i + 1, len(locs)):
        A, B = locs[i][1], locs[j][1]
        if any(bad(xorv(a, b), crit) for a in A for b in B):
            full += 1
            r = rules(locs[i][0], locs[j][0])
            for k in r: removed[k] = removed.get(k, 0) + 1
            if r: continue
            tot += 1
            t = tuple(sorted((typ(locs[i][0]), typ(locs[j][0])), reverse=True))
            beta[t] = beta.get(t, 0) + 1
for k in ('first half', 'one in the second EC', 'T or T-dagger'):
    print('malignant pairs removed by the rule', repr(k), removed.get(k, 0))
print('all', full, 'after the rules of the paper', tot)
for i in range(1, 9):
    print(i, [beta.get((i, j), 0) for j in range(1, i + 1)])
