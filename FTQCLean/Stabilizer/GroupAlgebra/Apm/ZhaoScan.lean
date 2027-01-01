/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Apm.ZhaoTableA1
import FTQCLean.Cert.ParitySearch

/-!
# Ordering the small-support search on the Zhao et al. code

The code is the one with `P = 96` in Table A1 of arXiv:2604.16209.
Order the columns by block, residue modulo three and then quotient.
Start only at the first site in each orbit. Select odd checks in the
first two layers preferentially, so the third-layer constraints prune
most of the subsequent search. Soundness does not depend on this
tie-breaking rule.
-/

open ParitySearch

namespace ApmZhaoTableA1.Scan

abbrev Col := ZMod 6 ⊕ ZMod 6
abbrev Site := Col × ZMod 96
abbrev Check := Fin 3 × ZMod 96
abbrev A := kasaiApmBlockHX 3 F G

def number : Col → ℕ := Sum.elim (·.val) (fun q => 6 + q.val)

def slot (p : Site) : ℕ := (3 * number p.1 + p.2.val % 3) * 32 + p.2.val / 3

def index (j : Check) : ℕ := 96 * j.1.val + j.2.val

/-- The unique check of a site in the given layer. -/
def atLayer (p : Site) (i : Fin 3) : Check := (i, (A i p.1)⁻¹.eval p.2)

def packed (p : Site) : ℕ :=
  2 ^ index (atLayer p 0) ||| 2 ^ index (atLayer p 1) ||| 2 ^ index (atLayer p 2)

def layout : Layout Site Check where
  slot := slot
  index := index
  block := Finset.univ.filter fun j => j.1 = 2
  choose p := atLayer p 2
  packed := packed
  incident j := blockColumns.map fun q => (q, (A j.1 q).eval j.2)

/-- For fast row selection, use the residue of the lowest set bit
modulo 293 as a key. Each table entry occupies nine bits. -/
def offsets : ℕ := Nat.rec 0 (fun i a =>
  Nat.lor a (Nat.shiftLeft i (9 * (2 ^ i % 293)))) 288

def pick (s : ℕ) : ℕ :=
  let v := Nat.sub s (Nat.land s (Nat.sub s 1))
  Nat.land 511 (Nat.shiftRight offsets (Nat.mul 9 (Nat.mod v 293)))

def rowAt (p : ℕ) : Check := (⟨p / 96 % 3,by omega⟩,(p : ZMod 96))

/-- Force reduction of the row number before building the packed row,
so kernel reduction can reuse the 288 possible values. -/
def lookup (p : ℕ) : Row :=
  Nat.rec (layout.row (rowAt 0)) (fun i _ => layout.row (rowAt (i + 1))) p

def query (s : ℕ) := lookup (pick s)

/-- Search all extensions of the designated least site up to weight ten. -/
def check (q : Col) (y : ZMod 96) := layout.branch query 5 (q,y)

end ApmZhaoTableA1.Scan
