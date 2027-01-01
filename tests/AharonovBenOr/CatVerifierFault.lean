/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Cat.Verification
/-!
# Internal faults on a four-wire qutrit cat

A probe dit shift after two of four SUMs yields an accepted branch.
Its supported words differ from every constant word at two or more sites.
A fresh comparison at the end rejects the same physical branch.
-/

open Matrix
open FTQCLean.AharonovBenOr
open Cat.Probe.Fault

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private abbrev Wire := Cat.Site (Fin 3)
private abbrev Word := Cat.Word (Fin 3) 3

private def pre : List Wire := [none, some 0]
private def post : List Wire := [some 1, some 2]
private theorem wire_nodup : (pre ++ post).Nodup := by decide
private theorem wire_all : ∀ i, i ∈ pre ++ post := by decide

private def checks : List (Fin 3) := [0, 1, 2]
private theorem checks_nodup : checks.Nodup := by decide
private theorem checks_all : ∀ k, k ∈ checks := by decide

private def pattern (a : ZMod 3) : Word := fun w => a + if w ∈ post then 1 else 0

private theorem unshift_pattern : unshift 3 post.toFinset 1 (pattern 0) = 0 := by decide

private theorem clean_zero : Cat.catKet 3 (0 : Word) = quditAmplitude 3 := by
  simp [Cat.catKet, Cat.partialCat, Cat.onSupport]

private theorem amplitude_ne_zero : quditAmplitude 3 ≠ 0 := by
  have h : Real.sqrt (3 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  exact inv_ne_zero (by exact_mod_cast h)

-- Nonzero *physical* accepted amplitude at the word (0,0,1,1).
example :
    (physicalBranch 3 pre post 1 0 (selected 3 pre post 1 0 0) *ᵥ Cat.catKet 3)
      (pattern 0) = quditAmplitude 3 ∧ quditAmplitude 3 ≠ 0 := by
  refine ⟨?_, amplitude_ne_zero⟩
  rw [physical_zero_cat 3 pre post wire_nodup wire_all, ite_eq_left rfl,
    unshift_pattern, clean_zero]

-- A single candidate dit shift from the clean cat cannot yield any of these words.
example : ∀ a b : ZMod 3,
    2 ≤ (Finset.univ.filter fun w : Wire => pattern a w ≠ b).card := by decide

example :
    (Cat.Equality.physicalBranch 3 (Cat.Equality.adjacent 3) checks
        (Cat.Equality.selected 3 (Cat.Equality.adjacent 3) checks 0) *
      physicalBranch 3 pre post 1 0 (selected 3 pre post 1 0 0)) *ᵥ Cat.catKet 3 = 0 :=
  corrected_zero_cat 3 pre post wire_nodup wire_all (by decide) 0
    (by decide) (by decide) checks checks_nodup checks_all

-- A phase on the shared probe changes the report of a clean candidate.
example : physicalBranch 3 pre post 0 1 (selected 3 pre post 0 1 0) *ᵥ Cat.catKet 3 = 0 := by
  rw [physical_zero_cat 3 pre post wire_nodup wire_all, ite_eq_right (by decide)]

-- A wrong comparison report selects a different fiber; it makes no wire shift.
example :
    Cat.Equality.misreportedBranch 3 (Cat.Equality.adjacent 3) checks 0 1 0 =
      Cat.Equality.branch 3 (Cat.Equality.adjacent 3) ![2, 0, 0] := by
  rw [Cat.Equality.misreportedBranch_eq 3 _ _ checks_nodup checks_all]
  congr 1
  decide
