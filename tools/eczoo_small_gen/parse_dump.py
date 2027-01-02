import re, sys
def entries(path):
    txt = open(path).read()
    out = []
    for blk in txt.split('===== ')[1:]:
        head, _, body = blk.partition('\n')
        parts = [p.strip() for p in head.split('|')]
        rows = []
        for line in body.split('\n'):
            if '&' in line and '\\\\' in line or (('&' in line) and re.search(r'[XYZI]\s*$', line.strip())):
                toks = [t.strip() for t in line.replace('\\\\','').split('&')]
                toks = [re.sub(r'[{}\\ ]|text|mathrm','',t) for t in toks]
                if all(t in ('X','Y','Z','I','0','1','') for t in toks) and toks:
                    rows.append(toks)
        out.append(dict(file=parts[0], id=parts[1], title=parts[2], rows=rows, body=body))
    return out
if __name__ == '__main__':
    for e in entries(sys.argv[1]):
        r = e['rows']
        print(e['id'], '|', e['title'][:50], '|', len(r), 'x', (len(r[0]) if r else 0))
