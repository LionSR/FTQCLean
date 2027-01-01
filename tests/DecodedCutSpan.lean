/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Location.DecodedCutSpan
import Mathlib.Tactic.NormNum

/-! Regression checks for coherent logical output with retained decoder records. -/

open scoped ComplexConjugate BigOperators
open FTQCLean.Location.DecodedCutSpan

private def ket (b : Bool) : ℂ := if b then 0 else 1

private def leftRecord (x : Bool × Bool) : ℂ :=
  if x.1 || x.2 then 0 else 1

private def rightRecord (x : Bool × Bool) : ℂ :=
  if !x.1 && x.2 then 1 else 0

private theorem leftRay : leftRecord ∈ ray ket :=
  ⟨ket, by funext x; obtain ⟨a, b⟩ := x; cases a <;> cases b <;> simp [leftRecord, ket]⟩

private theorem rightRay : rightRecord ∈ ray ket :=
  ⟨fun b => if b then 1 else 0,
    by funext x; obtain ⟨a, b⟩ := x; cases a <;> cases b <;> simp [rightRecord, ket]⟩

/-- Different transcripts and phase-sensitive superpositions stay in the ray. -/
example : leftRecord + Complex.I • rightRecord ∈ ray ket :=
  (ray ket).add_mem leftRay ((ray ket).smul_mem _ rightRay)

/-- A zero branch is legal and does not have to be normalized. -/
example : (0 : Bool × Bool → ℂ) ∈ ray ket := (ray ket).zero_mem

/-- Opposite environment records give the same reduced logical state. -/
example (i j : Bool) : reduced leftRecord i j = reduced rightRecord i j := by
  cases i <;> cases j <;> simp [leftRecord, rightRecord, reduced]

/-- An outcome with the opposite logical sign has matching computational
probabilities but a different logical coherence. -/
example :
    let plus : Bool × Unit → ℂ := fun _ => 1
    let minus : Bool × Unit → ℂ := fun x => if x.1 then -1 else 1
    (∀ i, reduced plus i i = reduced minus i i) ∧
      reduced plus false true ≠ reduced minus false true := by
  dsimp
  constructor
  · intro i
    cases i <;> simp [reduced]
  · norm_num [reduced]

/-- A schedule can replace one environment record by another and add an
impossible outcome without changing the decoded output. -/
example (i j : Bool) :
    (∑ _h : Unit, reduced leftRecord i j) =
      ∑ b : Bool, reduced (if b then rightRecord else 0) i j := by
  have hn : ∑ b : Bool, ket b * conj (ket b) = 1 := by simp [ket]
  have hleft : ∑ _h : Unit, mass leftRecord = 1 := by simp [leftRecord, mass, reduced]
  have hright : ∑ b : Bool, mass (if b then rightRecord else 0) = 1 := by
    simp [rightRecord, mass, reduced]
  have hcol : ∀ b : Bool, (if b then rightRecord else 0) ∈ ray ket := by
    intro b
    cases b
    · exact (ray ket).zero_mem
    · exact rightRay
  exact (summed_reduced_eq ket hn (fun _ : Unit => leftRecord) (fun _ => leftRay) hleft i j).trans
    (summed_reduced_eq ket hn _ hcol hright i j).symm

private def copyRecord (h : Bool) (x : Bool × Bool) (a : Bool) : ℂ :=
  if x.1 = a ∧ x.2 = h ∧ !h then 1 else 0

/-- An impossible history does not affect completeness of the stacked decoder. -/
example (v : Bool → ℂ) :
    (∑ h, mass (fun x => ∑ a, copyRecord h x a * v a)) = ketMass v := by
  refine summed_mass_of_complete_columns copyRecord ?_ v
  intro a b
  cases a <;> cases b <;> simp [copyRecord]
