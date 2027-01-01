exec(open('lean_tab.py').read().split("# E2 image check")[0])
# mirror invN as Lean will define it
def invN(a):
    s=pm(a,a); cur=pm(s,s); acc=s
    for _ in range(9):
        acc=pm(acc,cur); cur=pm(cur,cur)
    return acc
for c in range(1,2048):
    a=combN(c); assert cmulN(revN(invN(a)),a)==u
rows=[tuple(map(int,l.split()[:4])) for l in open('wit.txt')]
rows=[(c,(revN(invN(combN(c))) if c else 0),p,wx,wz) for c,p,wx,wz in rows]
L=[]
L.append("/-\nCopyright (c) 2026 FTQCLean contributors. All rights reserved.\nReleased under Apache 2.0 license as described in the file LICENSE.\nAuthors: FTQCLean contributors\n-/\nimport Mathlib.Init\n")
L.append("/-!\n# Witness table for the order-23 case of the self-dual `(24, 2^24, 10)` question\n\nRows `(c, q, p, wx, wz)`: for the element `a = combN c` of the field `e₁ R`, `q` is a\npolynomial with `q a = u` (if `c ≠ 0`); for `λ = a`, the word `(wx | wz)` (bit masks on 24\nsites) has weight at most 8 and equals `act p (u | λ) + v` with `v` in the image of `e₂` and\northogonal to every shift of `(u | λ)`. The rows were found by a computer search\n(`docs/research/selfdual/sd24/lean_tab.py`, `dump.py`, `wit.c`, `mkdata.py`) and are checked in\n`FTQCLean.Stabilizer.CodeFamilies.SelfDual24Order23Check`.\n-/\n")
L.append("namespace SelfDual24\n")
CH=128
for k in range(0,2048,CH):
    L.append(f"/-- Witness rows `(c, q, p, wx, wz)` for `{k} ≤ c < {k+CH}`. -/")
    L.append(f"def witnessChunk{k//CH} : List (Nat × Nat × Nat × Nat × Nat) := [")
    body=[]; line=""
    chunk=rows[k:k+CH]
    for i2,(c,q,p,wx,wz) in enumerate(chunk):
        item=f"({c}, {q}, {p}, {wx}, {wz})"+("," if i2<len(chunk)-1 else "")
        if len(line)+len(item)+1>96:
            body.append("  "+line.rstrip()); line=""
        line+=item+" "
    body.append("  "+line.rstrip()+"]\n")
    L.extend(body)
L.append("\nend SelfDual24\n")
open('FTQCLean/Stabilizer/CodeFamilies/SelfDual24Order23Data.lean','w').write("\n".join(L))
print(max(len(x) for x in body))
