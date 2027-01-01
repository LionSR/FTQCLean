# Generate FTQCLean/Stabilizer/Bounds/DegenerateHammingTwo.lean from certs_all.json.
import json, sys, textwrap
c = json.load(open('certs_all.json'))
lo, hi = int(sys.argv[1]), int(sys.argv[2]); out = sys.argv[3]

def fmt_list(l, indent):
    items = [f'({j}, {v})' for j, v in l]
    lines, cur = [], indent + '['
    for k, it in enumerate(items):
        piece = it + (', ' if k < len(items) - 1 else ']')
        if len(cur) + len(piece) > 99 and cur.strip() != '[':
            lines.append(cur.rstrip()); cur = indent + ' ' + piece
        else: cur += piece
    if not items: cur += ']'
    lines.append(cur)
    return '\n'.join(lines)

cases = []
for n in range(lo, hi + 1):
    d = c[str(n)]
    cB = [(j, v) for j, v in enumerate(d['wB']) if v]; cS = [(j, v) for j, v in enumerate(d['wS']) if v]
    cases.append(f"  | {n} => ⟨{d['k0']},\n" + fmt_list(cB, '    ') + ',\n' + fmt_list(cS, '    ') + '⟩')
data = '\n'.join(cases)
src = open('DegenerateHammingTwo.template.lean').read()
src = src.replace('@@DATA@@', data).replace('@@LO@@', str(lo)).replace('@@HI@@', str(hi))
open(out, 'w').write(src)
