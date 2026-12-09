import gf2
from gf2 import *

def lean_letters(s):
    return '[' + ', '.join(s) + ']'

def rows_block(strs, indent='  '):
    lines = []
    for i, s in enumerate(strs):
        lines.append(indent + lean_letters(s) + (',' if i < len(strs) - 1 else ''))
    return '\n'.join(lines)

def wrap_pairs(pairs, indent='    ', width=98):
    items = ['(%d, %d)' % p for p in pairs]
    lines = []; cur = indent
    for i, it in enumerate(items):
        piece = it + (', ' if i < len(items) - 1 else '')
        if len(cur) + len(piece.rstrip()) > width:
            lines.append(cur.rstrip()); cur = indent
        cur += piece
    lines.append(cur.rstrip())
    return '\n'.join(lines)

def analyze_stab(n, strs):
    G = parse_paulis(strs)
    m = len(G)
    for a in G:
        for b in G:
            assert symp(a, b) == 0, 'noncommuting'
    assert rank([vec(n, g) for g in G]) == m, 'dependent generators'
    k = n - m
    LX, LZ = logical_frame(n, G)
    assert len(LX) == k
    L = LX + LZ
    W = dual_family(n, G + L)
    d, dw, smin, sw = stab_distance(n, G, L)
    pure = smin is None or smin >= d
    notcss = any(symp((g[0], 0), u) for g in G for u in G + L)
    return dict(G=G, k=k, L=L, W=W, d=d, dw=dw, pure=pure, smin=smin, sw=sw, notcss=notcss)

def emit_stab(spec):
    n = spec['n']; strs = spec['gens']
    a = analyze_stab(n, strs)
    k, d = a['k'], a['d']
    zk, zd = spec['zoo']
    status = 'agree' if (k, d) == (zk, zd) else 'DISAGREE'
    ns = spec['ns']
    out = []
    out.append(f"/-! ### {spec['title']} -/\n")
    out.append(f"namespace {ns}\n")
    out.append("open PackedStab.Letter in")
    out.append(f"/-- The {n - k} stabilizer generators, {spec['gsrc']}. -/")
    out.append("def gens : List PackedStab.Row := List.map PackedStab.rowOf [")
    out.append(rows_block(strs) + ']\n')
    out.append("open PackedStab.Letter in")
    out.append("/-- The certificate: logical operators, the dual family, a logical operator of minimum")
    out.append("weight. -/")
    out.append("def cert : PackedStab.Cert where")
    out.append("  logs := List.map PackedStab.rowOf [")
    out.append(rows_block([to_str(n, r) for r in a['L']], '    ') + ']')
    out.append("  dest :=")
    out.append("    [" + wrap_pairs(a['W'], '', 200)[0:0] )
    out[-1] = "    [" + wrap_pairs(a['W'], '     ').lstrip() + "]"
    out.append(f"  upper := PackedStab.rowOf {lean_letters(to_str(n, a['dw']))}\n")
    pure = 'true' if a['pure'] else 'false'
    out.append(f"theorem check_eq : PackedStab.check {n} gens {k} {d} {pure} cert = true := by")
    out.append("  decide +kernel\n")
    out.append(f"/-- {spec['doc']}\n")
    out.append(f"Error Correction Zoo: <https://errorcorrectionzoo.org/c/{spec['id']}> -/")
    out.append(f"def code : StabCode (Fin {n}) :=")
    out.append(f"  PackedStab.code {n} gens (PackedStab.isValid_of_check check_eq)\n")
    out.append(f"/-- The code encodes `{k}` logical qubit{'s' if k != 1 else ''}. -/")
    out.append(f"theorem numLogical_code : code.numLogical = {k} :=")
    out.append("  (PackedStab.numLogical_eq_and_distance_eq check_eq _).1\n")
    out.append(f"/-- The code has distance `{d}`. -/")
    out.append(f"theorem distance_code : code.distance = {d} :=")
    out.append("  (PackedStab.numLogical_eq_and_distance_eq check_eq _).2\n")
    facts = [f'[[{n},{k},{d}]]']
    if a['pure']:
        out.append("/-- The code is pure, hence not degenerate. -/")
        out.append("theorem not_isDegenerate : ¬ code.IsDegenerate :=")
        out.append("  PackedStab.not_isDegenerate_of_check check_eq _\n")
        facts.append('not degenerate (pure)')
    else:
        out.append(f"/-- The code is degenerate: it has a stabilizer element of weight {a['smin']}. -/")
        out.append("theorem isDegenerate : code.IsDegenerate :=")
        out.append("  PackedStab.isDegenerate_of_check check_eq _")
        out.append(f"    (v := ({a['sw'][0]}, {a['sw'][1]})) (by decide +kernel)\n")
        facts.append('degenerate')
    if a['notcss']:
        out.append("/-- The stabilizer group is not CSS. -/")
        out.append("theorem not_isCSS : ¬ code.IsCSS :=")
        out.append("  PackedStab.not_isCSS_of_check _ (U := gens ++ cert.logs) (by decide +kernel)")
        out.append("    (by decide +kernel)\n")
        facts.append('not CSS')
    out.append(f"end {ns}\n")
    info = dict(n=n, k=k, d=d, zoo=spec['zoo'], status=status, facts=facts, pure=a['pure'])
    return '\n'.join(out), info
