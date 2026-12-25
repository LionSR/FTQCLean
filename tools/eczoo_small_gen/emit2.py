import sys
sys.path.insert(0, '/tmp/claude-0/s/057339330506/scratchpad/gen')
from gf2 import *
from emit import analyze_stab, rows_block, lean_letters, wrap_pairs
from specs import *

def is_css_form(rows):
    return all(set(r) <= set('XI') or set(r) <= set('ZI') for r in rows)

def wrap_list(items, indent, width=100, open_='[', close_=']'):
    """render a list of ints as Lean list over several lines"""
    s = [str(x) for x in items]
    lines = []; cur = indent + open_
    for i, it in enumerate(s):
        piece = it + (', ' if i < len(s) - 1 else '')
        if len(cur) + len(piece.rstrip()) > width - 10:
            lines.append(cur.rstrip()); cur = indent + ' '
        cur += piece
    cur += close_
    lines.append(cur)
    return '\n'.join(lines)

def pmat(rows, m, n, indent='  '):
    body = wrap_list(rows, '', 200)
    one = f"(⟨{body}, rfl⟩ : PMat {m} {n})"
    if len(indent) + len(one) <= 98:
        return one
    return f"(⟨{wrap_list(rows, indent + '  ')[len(indent)+2:]}, rfl⟩ :\n{indent}  PMat {m} {n})"

def min_weight_span(rows):
    best = None
    r = [rows[i] for i in row_basis(rows)]
    for c in range(1, 1 << len(r)):
        v = 0
        for i in range(len(r)):
            if c >> i & 1: v ^= r[i]
        w = popcount(v)
        if best is None or w < best: best = w
    return best

def gen_doc(sp, n, k, d):
    return (f"The `[[{n}, {k}, {d}]]` code with the stabilizer generators of {sp['src']}, as listed "
            f"by the Error Correction Zoo.")

def wrap_doc(text, indent=''):
    words = text.split(' ')
    lines = []; cur = indent + '/-- '
    for w in words:
        if len(cur) + len(w) + 1 > 100:
            lines.append(cur.rstrip()); cur = indent
        cur += w + ' '
    lines.append(cur.rstrip())
    return '\n'.join(lines)

def emit_css(sp, rows):
    n = len(rows[0])
    G = parse_paulis(rows)
    HX = [g[0] for g in G if g[0]]; HZ = [g[1] for g in G if g[1]]
    mX, mZ = len(HX), len(HZ)
    selX, RX = rank_cert(HX, n); selZ, RZ = rank_cert(HZ, n)
    rX, rZ = len(selX), len(selZ)
    LX, LZ = css_frame(HX, HZ, n)
    k = len(LX); assert rX + rZ + k == n
    dX, vX = bin_min_logical(HZ, LZ, n); dZ, vZ = bin_min_logical(HX, LX, n)
    d = min(dX, dZ)
    zn, zk, zd = sp['zoo']
    assert (n, k, d) == (zn, zk, zd), ('DISAGREE', sp['id'], (n, k, d), sp['zoo'])
    wX = min_weight_span(HX); wZ = min_weight_span(HZ)
    pure = wX >= d and wZ >= d
    ns = sp['ns']
    o = []
    o.append(f"/-! ### The `[[{n}, {k}, {d}]]` code `{sp['id']}` -/\n")
    o.append(f"namespace {ns}\n")
    o.append(wrap_doc(f"The `X`-type checks, from {sp['src']}. -/"))
    o.append(f"def HX : PMat {mX} {n} := {pmat(HX, mX, n)[1:].split(' : PMat')[0].rstrip()[:-0] if False else ''}" if False else f"def HX : PMat {mX} {n} :=\n  ⟨{wrap_list(HX, '    ')[4:]}, rfl⟩\n")
    o.append(f"/-- The `Z`-type checks. -/")
    o.append(f"def HZ : PMat {mZ} {n} :=\n  ⟨{wrap_list(HZ, '    ')[4:]}, rfl⟩\n")
    o.append("theorem checkCSS_eq : checkCSS HX HZ = true := by decide +kernel\n")
    o.append("/-- The certificate: a logical frame, rank certificates, and logical operators of minimum")
    o.append("weight. -/")
    o.append(f"def cert : PackedCSS.Cert {n} {k} {rX} {rZ} where")
    o.append(f"  LX := ⟨{wrap_list(LX, '    ')[4:]}, rfl⟩")
    o.append(f"  LZ := ⟨{wrap_list(LZ, '    ')[4:]}, rfl⟩")
    o.append(f"  selX := {wrap_list(selX, '    ')[4:]}")
    o.append(f"  RX := ⟨{wrap_list(RX, '    ')[4:]}, rfl⟩")
    o.append(f"  selZ := {wrap_list(selZ, '    ')[4:]}")
    o.append(f"  RZ := ⟨{wrap_list(RZ, '    ')[4:]}, rfl⟩")
    o.append(f"  vX := {vX}")
    o.append(f"  vZ := {vZ}\n")
    o.append(f"theorem check_eq : PackedCSS.check HX HZ {dX} {dZ} cert = true := by decide +kernel\n")
    o.append(wrap_doc(gen_doc(sp, n, k, d)))
    o.append("")
    o.append(f"Error Correction Zoo: <https://errorcorrectionzoo.org/c/{sp['id']}> -/")
    o.append(f"def code : CSSCode (Fin {n}) := PackedCSS.code HX HZ checkCSS_eq\n")
    o.append(f"/-- The code encodes `{k}` logical qubit{'s' if k != 1 else ''}. -/")
    o.append(f"theorem numLogical_code : code.toStabCode.numLogical = {k} :=")
    o.append("  (PackedCSS.params check_eq checkCSS_eq).1\n")
    o.append(f"/-- The `X`-distance is `{dX}`. -/")
    o.append(f"theorem xDistance_code : code.xDistance = {dX} :=")
    o.append("  (PackedCSS.params check_eq checkCSS_eq).2.1\n")
    o.append(f"/-- The `Z`-distance is `{dZ}`. -/")
    o.append(f"theorem zDistance_code : code.zDistance = {dZ} :=")
    o.append("  (PackedCSS.params check_eq checkCSS_eq).2.2.1\n")
    o.append(f"/-- The code has distance `{d}`. -/")
    o.append(f"theorem distance_code : code.toStabCode.distance = {d} :=")
    o.append("  (PackedCSS.params check_eq checkCSS_eq).2.2.2.trans (by norm_num)\n")
    o.append("/-- The stabilizer group is CSS. -/")
    o.append("theorem isCSS_code : code.toStabCode.IsCSS := code.isCSS_toStabCode\n")
    facts = [f'[[{n},{k},{d}]]', f'dX={dX}', f'dZ={dZ}', 'CSS']
    if pure:
        PX = nullspace(HX, n); PZ = nullspace(HZ, n)
        o.append("/-- Every nonidentity stabilizer element has weight at least the distance: the code is")
        o.append("pure, hence not degenerate. -/")
        o.append("theorem not_isDegenerate : ¬ code.toStabCode.IsDegenerate :=")
        o.append("  PackedCSS.not_isDegenerate checkCSS_eq")
        o.append(f"    (PX := {pmat(PX, len(PX), n, '    ')})")
        o.append(f"    (PZ := {pmat(PZ, len(PZ), n, '    ')})")
        o.append("    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)")
        o.append("    distance_code\n")
        facts.append('not degenerate')
    else:
        i = [j for j, h in enumerate(HX) if 0 < popcount(h) < d]
        t = 'X'
        if not i:
            i = [j for j, h in enumerate(HZ) if 0 < popcount(h) < d]; t = 'Z'
        if i:
            w = popcount((HX if t == 'X' else HZ)[i[0]])
            o.append(f"/-- The code is degenerate: its `{t}`-check number `{i[0]}` has weight `{w}`. -/")
            o.append("theorem isDegenerate : code.toStabCode.IsDegenerate :=")
            o.append(f"  PackedCSS.isDegenerate_of_row{t} checkCSS_eq ⟨{i[0]}, by decide⟩ (by decide +kernel)")
            o.append("    distance_code\n")
            facts.append('degenerate')
        else:
            facts.append('degeneracy not proved')
    o.append(f"end {ns}\n")
    return '\n'.join(o), dict(n=n, k=k, d=d, dX=dX, dZ=dZ, facts=facts, kind='css')

def emit_stab2(sp, rows):
    from emit import emit_stab
    n = len(rows[0])
    a = analyze_stab(n, rows)
    zn, zk, zd = sp['zoo']
    assert (n, a['k'], a['d']) == (zn, zk, zd), ('DISAGREE', sp['id'], (n, a['k'], a['d']), sp['zoo'])
    spec = dict(id=sp['id'], ns=sp['ns'], title=f"The `[[{n}, {a['k']}, {a['d']}]]` code `{sp['id']}`",
                n=n, gens=rows, gsrc='from ' + sp['src'], doc=gen_doc(sp, n, a['k'], a['d']),
                zoo=(zk, zd))
    txt, info = emit_stab(spec)
    out = []
    for line in txt.split('\n'):
        if len(line) > 100 and line.startswith('/-- '):
            out.append(wrap_doc(line[4:]))
        else:
            out.append(line)
    txt = '\n'.join(out)
    info['kind'] = 'stab'
    return txt, info

def emit_one(sp):
    rows = rows_of(sp)
    if is_css_form(rows):
        return emit_css(sp, rows)
    return emit_stab2(sp, rows)

HEADER = '''/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Zoo.PackedCSS
'''

def emit_file(path, title, intro, ids):
    blocks = []; infos = []
    sps = [sp for sp in SPECS if sp['id'] in ids]
    for sp in sps:
        t, info = emit_one(sp); blocks.append(t); info['id'] = sp['id']; info['ns'] = sp['ns']
        infos.append(info)
    lst = '\n'.join(f"* `Zoo.{i['ns']}.code`: `[[{i['n']}, {i['k']}, {i['d']}]]`, Zoo `{i['id']}`." for i in infos)
    doc = f'''
/-!
# {title}

{intro}

Each code is given by explicit stabilizer generators and its parameters are proved by one
`decide +kernel` on a certificate: codes whose generators are `X`-type or `Z`-type go through
`PackedCSS.check`, the others through `PackedStab.check`. Where the generators are taken from
a tableau of the Error Correction Zoo, the docstring of the code names the paper the tableau
comes from; where the Zoo describes the generators in words, the docstring states them.

## Main definitions

{lst}
'''
    doc += '-/\n\nopen FTQCLean.Cert\n\nnamespace Zoo\n\n'
    body = HEADER + doc + '\n'.join(blocks) + '\nend Zoo\n'
    # fix stab blocks references: emit_stab uses PackedStab.Row etc already
    open(path, 'w').write(body)
    return infos
