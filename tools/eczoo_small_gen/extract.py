import re, os, sys
ROOT = sys.argv[1]
def clean(t):
    t = re.sub(r'\\(text|mathrm|mathtt|textsf)', '', t)
    t = re.sub(r'\\(color|textcolor)\{[^}]*\}', '', t)
    t = re.sub(r'\\(hline|cdot|,|;|!|quad)', '', t)
    t = re.sub(r'[{}\s$]', '', t)
    return t
def mats(txt):
    res = []
    for m in re.finditer(r'\\begin\{(array|smallmatrix|pmatrix|bmatrix|matrix)\}(\{[^}]*\})?(.*?)\\end\{\1\}', txt, re.S):
        body = m.group(3)
        rows = []
        for r in re.split(r'\\\\', body):
            r = r.strip()
            if not r: continue
            cells = [clean(c) for c in r.split('&')]
            if len(cells) == 1:
                c = cells[0]
                if re.fullmatch(r'[IXYZ01]+', c): cells = list(c)
            rows.append(cells)
        rows = [r for r in rows if r and any(c for c in r)]
        res.append(rows)
    return res
out = {}
for dp, dn, fn in os.walk(ROOT):
    for f in fn:
        if f.endswith('.yml'):
            txt = open(os.path.join(dp, f)).read()
            cid = re.search(r'^code_id:\s*(\S+)', txt, re.M).group(1)
            ms = mats(txt)
            out[cid] = ms
for cid in sorted(out):
    print('#', cid, [ (len(m), len(m[0]) if m else 0) for m in out[cid]])
    for m in out[cid]:
        print('  M')
        for r in m: print('   ', ''.join(c if len(c)==1 else '['+c+']' for c in r))
