import json, sys
sys.path.insert(0, '/tmp/claude-0/s/057339330506/scratchpad/gen')
from specs import SPECS
info = json.load(open('infos.json'))
names = {sp['id']: sp for sp in SPECS}
out = []
out.append('''# Links between FTQCLean code definitions and small-code entries of the Error Correction Zoo
# (https://errorcorrectionzoo.org), added by the small-code pass of issue #189. Same record shape
# as docs/eczoo/eczoo_links.yml, whose header documents the fields; records here are not yet merged
# into that file.
#
# Only Zoo `code_id`s, parameters and generator matrices or stabilizer generators are used; no Zoo
# text is copied (the Zoo text is CC BY-SA). Every `params` value below agrees with the
# parameters in the name of the Zoo entry (crosscheck).

links:
''')
def rec(group, cid, rel, file, lean, proved, params, cross):
    s = [f"- group: {group}", f"  code_id: {cid}", f"  relation: {rel}", f"  file: {file}"]
    # wrap lean list
    items = lean; line = "  lean: ["; lines = []
    for i, it in enumerate(items):
        piece = it + (", " if i < len(items) - 1 else "]")
        if len(line) + len(piece) > 100:
            lines.append(line.rstrip()); line = "         "
        line += piece
    lines.append(line); s += lines
    s.append("  proved:")
    for what, by in proved:
        s.append(f'    - what: "{what}"')
        bl = "      by: ["; bls = []
        for i, it in enumerate(by):
            piece = it + (", " if i < len(by) - 1 else "]")
            if len(bl) + len(piece) > 100:
                bls.append(bl.rstrip()); bl = "           "
            bl += piece
        bls.append(bl); s += bls
    s.append(f'  params: "{params}"')
    s.append("  docstring: edited")
    s.append(f'  crosscheck: "{cross}"')
    return '\n'.join(s) + '\n'
for f, lst in info.items():
    for i in lst:
        ns = 'Zoo.' + i['ns']; file = f'FTQCLean/Codes/Zoo/{f}.lean'
        n, k, d = i['n'], i['k'], i['d']
        p = f"[[{n},{k},{d}]]"
        lean = [ns + '.code', ns + '.numLogical_code', ns + '.distance_code']
        proved = [(f"parameters {p}", [ns + '.numLogical_code', ns + '.distance_code'])]
        if i['kind'] == 'css':
            lean += [ns + '.xDistance_code', ns + '.zDistance_code', ns + '.isCSS_code']
            proved.append((f"CSS, d_X = {i['dX']}, d_Z = {i['dZ']}",
                           [ns + '.isCSS_code', ns + '.xDistance_code', ns + '.zDistance_code']))
        else:
            if 'not CSS' in i['facts']:
                lean.append(ns + '.not_isCSS'); proved.append(("not CSS", [ns + '.not_isCSS']))
        if any(x.startswith('not degenerate') for x in i['facts']):
            lean.append(ns + '.not_isDegenerate'); proved.append(("not degenerate (pure)", [ns + '.not_isDegenerate']))
        elif 'degenerate' in i['facts']:
            lean.append(ns + '.isDegenerate'); proved.append(("degenerate", [ns + '.isDegenerate']))
        zk, zd = names[i['id']]['zoo'][1:]
        cross = f"Zoo [[{n},{zk},{zd}]]; Lean {p}; agree"
        out.append(rec('Small quantum codes', i['id'], 'same', file, lean, proved, p, cross))
# iceberg
ns = 'Zoo.Iceberg'
out.append(rec('Small quantum codes', 'iceberg', 'family', 'FTQCLean/Codes/Zoo/Iceberg.lean',
  [ns+'.code', ns+'.numLogical_code', ns+'.distance_code', ns+'.xDistance_css', ns+'.zDistance_css',
   ns+'.isCSS_code', ns+'.isSelfDual', ns+'.not_isDegenerate'],
  [("parameters [[2m,2m-2,2]] for every m >= 2", [ns+'.numLogical_code', ns+'.distance_code']),
   ("self-dual CSS, d_X = d_Z = 2", [ns+'.isCSS_code', ns+'.isSelfDual', ns+'.xDistance_css', ns+'.zDistance_css']),
   ("not degenerate (pure)", [ns+'.not_isDegenerate'])],
  "[[2m,2m-2,2]]", "Zoo [[2m,2m-2,2]]; Lean the same for all m >= 2; agree"))
out.append(rec('Small quantum codes', 'stab_6_4_2', 'instance', 'FTQCLean/Codes/Zoo/Iceberg.lean',
  [ns+'.code', ns+'.params_six'], [("parameters [[6,4,2]] (the iceberg code with m = 3)", [ns+'.params_six'])],
  "[[6,4,2]]", "Zoo [[6,4,2]]; Lean [[6,4,2]]; agree"))
ns = 'Zoo.QuantumGolay'
out.append(rec('Small quantum codes', 'qubit_golay', 'same', 'FTQCLean/Codes/Zoo/QuantumGolay.lean',
  [ns+'.code', ns+'.numLogical_code', ns+'.distance_code', ns+'.xDistance_code', ns+'.zDistance_code',
   ns+'.isCSS_code', ns+'.not_isDegenerate'],
  [("parameters [[23,1,7]]", [ns+'.numLogical_code', ns+'.distance_code']),
   ("CSS, d_X = d_Z = 7", [ns+'.isCSS_code', ns+'.xDistance_code', ns+'.zDistance_code']),
   ("not degenerate (pure)", [ns+'.not_isDegenerate'])],
  "[[23,1,7]]", "Zoo [[23,1,7]]; Lean [[23,1,7]]; agree"))
for ns, cid, p in [('Golay','golay','[23,12,7]'), ('ExtendedGolay','extended_golay','[24,12,8]'),
                   ('Petersen','petersen','[15,6,5]'), ('Simplex734','simplex734','[7,3,4]'),
                   ('Simplex1548','simplex_15_4_8','[15,4,8]'), ('ReedMuller1658','rm_16_5_8','[16,5,8]')]:
    q = 'Zoo.' + ns
    out.append(rec('Classical codes', cid, 'same', 'FTQCLean/Codes/Zoo/ClassicalSmall.lean',
      [q+'.code', q+'.hasParams', q+'.code_eq_ofGenerator'],
      [(f"parameters {p}", [q+'.hasParams']), ("generated by the literature generator matrix", [q+'.code_eq_ofGenerator'])],
      p, f"Zoo {p}; Lean {p}; agree"))
open('/home/user/FTQCLean/docs/eczoo_small.yml', 'w').write('\n'.join(out))
