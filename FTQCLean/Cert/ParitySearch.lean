/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Cert.BitCheck
import Mathlib.Data.Finset.Basic

/-!
# A search for small even supports of sparse binary checks

The search checks one unsatisfied equation at a time. Its branching
factor is bounded by the row weight. A distinguished set of disjoint
checks covering the columns gives a stronger pruning rule, implemented
with bit operations on naturals for reduction in the Lean kernel.
See `ParitySearchSound` for the invariant and soundness theorem.
-/

namespace ParitySearch

/-- One bit marks the variable, one names its distinguished check,
and `bits` gives its full contribution to the syndrome. -/
structure Entry where
  mark : ℕ
  tag : ℕ
  bits : ℕ

/-- A row carries a bit selecting it, its incident entries, and the
union of their tags for a quick impossibility test. -/
structure Row where
  test : ℕ
  tags : ℕ
  entries : List Entry

def tags (es : List Entry) : ℕ := List.rec 0 (fun e _ t => Nat.lor e.tag t) es

/-- A query is a proposed row to branch on, as a function of the
current syndrome. The search checks that the proposed row is odd.
A poor choice can fail the certificate but cannot give a false proof. -/
def oddRow (r : Row) (s : ℕ) := !(Nat.beq (Nat.land s r.test) 0)

/-- `scan query fuel used s cap` rules out clearing `s` with at most
`fuel` further unused columns. Each change of an even distinguished
check to odd costs one unit of `cap`. At zero budget, every remaining
selection must hit an odd distinguished check. -/
def scan (query : ℕ → Row) (fuel : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun _ s _ => oddRow (query s) s)
    (fun _ recn used s cap =>
      let row := query s
      oddRow row s &&
      (bif Nat.beq cap 0 then
        Nat.beq (Nat.land s row.tags) 0 || BitCheck.allR row.entries fun a =>
          Nat.beq (Nat.land s a.tag) 0 || !(Nat.beq (Nat.land used a.mark) 0) ||
          recn (Nat.lor used a.mark) (Nat.xor s a.bits) 0
       else BitCheck.allR row.entries fun a =>
          !(Nat.beq (Nat.land used a.mark) 0) ||
          recn (Nat.lor used a.mark) (Nat.xor s a.bits)
            (bif Nat.beq (Nat.land s a.tag) 0 then Nat.sub cap 1 else cap))) fuel

/-- Data for a checked search. `slot` orders the columns, `index`
numbers the equations, `incident` lists the columns in a row, and
`choose` assigns a check to each column in a distinguished partition. -/
structure Layout (ι ρ : Type) where
  slot : ι → ℕ
  index : ρ → ℕ
  block : Finset ρ
  choose : ι → ρ
  packed : ι → ℕ
  incident : ρ → List ι

namespace Layout

variable {ι ρ : Type} (L : Layout ι ρ)

def entry (i : ι) : Entry :=
  ⟨2 ^ L.slot i,2 ^ L.index (L.choose i),L.packed i⟩

def row (j : ρ) : Row :=
  let es := (L.incident j).map L.entry
  ⟨2 ^ L.index j,tags es,es⟩

/-- Start at a least column of a proposed even support of size at
most `2 * k`. Mark it and every smaller column as unavailable. -/
def branch (query : ℕ → Row) (k : ℕ) (i : ι) : Bool :=
  let a := L.entry i
  scan query (2 * k - 1) (a.mark * 2 - 1) a.bits (k - 1)

end Layout

end ParitySearch
