import sys, re
sys.path.insert(0, '/tmp/claude-0/s/057339330506/scratchpad/gen')
from extract_lib import mats
for f in sys.argv[1:]:
    txt = open(f).read()
    print('#', f, [ (len(m), len(m[0]) if m else 0) for m in mats(txt)])
    for m in mats(txt):
        for r in m: print('   ', ''.join(c if len(c)==1 else '['+c+']' for c in r))
    for l in re.findall(r'[^.]*generator polynomial[^.]*\.', txt)[:2]: print('  POLY:', l.strip()[:200])
