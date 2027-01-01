# Kernel benchmark of the pair check of a preparation: writes a Lean file that checks, by
# decide +kernel, a coset-table test on every sum of two of the first K single-fault signatures
# of the |0bar> preparation (seed 0).  Usage: python3 kernel_bench.py K [out.lean], then
# lake env lean out.lean (outside the repository).  K = 150 (11,325 sums) took about 70 s.
import sys, random
import os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from design import *
c=Circ(); A=anc(c,'0',ZERO,random.Random(0))
sg,nd=prep_singles(c,A)
S=sorted(set((d,x,z) for d,_,x,z,_ in sg))
vals=[(d<<34)|(x<<17)|z for d,x,z in S]
print(len(vals), nd, file=sys.stderr)
faces=[[0,1,2,3,4,5,6,7],[8,9,10,11],[0,7,8,9],[1,2,12,13],[3,4,14,15],[2,3,12,14],[6,7,9,10],[4,5,15,16]]
cols=[sum(1<<f for f,F in enumerate(faces) if q in F) for q in range(17)]
tbl=open(os.path.join(HERE, '../../FTQCLean/FT/Tower/Codes/D5/Code.lean')).read()
i=tbl.index('def leadTbl : List ℕ :=')+len('def leadTbl : List ℕ :=')
j=tbl.index('/-- The coset leader of the syndrome')
T=tbl[i:j].strip()
K=int(sys.argv[1])
out=f"""
def sig : List Nat := {vals[:K]}
def cols : List Nat := {cols}
def tbl : List Nat := {T}
def syn17 (m : Nat) : Nat := (List.range 17).foldl (fun a q => if m.testBit q then a ^^^ cols.getD q 0 else a) 0
def pc17 (m : Nat) : Nat := (List.range 17).foldl (fun a q => if m.testBit q then a + 1 else a) 0
-- per pair: syndrome of x and z residual, leader lookup, weight of corrected residual, and a
-- 70-bit detector key test
def good (s : Nat) : Bool :=
  let x := (s >>> 17) % 2^17
  let z := s % 2^17
  let d := s >>> 34
  let cx := x ^^^ tbl.getD (syn17 x) 0
  let cz := z ^^^ tbl.getD (syn17 z) 0
  decide (pc17 (cx ||| cz) ≤ 17) && decide (d < 2^80)
def allPairs : List Nat → Bool
  | [] => true
  | a :: r => r.all (fun b => good (a ^^^ b)) && good a && allPairs r
theorem bench : allPairs sig = true := by decide +kernel
"""
open(sys.argv[2] if len(sys.argv) > 2 else 'bench.lean', 'w').write(out)
