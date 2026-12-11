/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators

/-!
# Signed local deviations as linear combinations of physical realizations

A marked fault inserts the difference between the physical operation and
a scaled ideal operation. Multilinearity expands this signed term over
genuine physical fault subsets of the marked set. Thus an exact linear
observable on every unmarked-good realization applies to the signed
terms as well; no individual signed term is treated as a probability.
-/

open Finset
open scoped BigOperators

namespace FTQCLean.SignedExpansion

variable {Loc R : Type} [Fintype Loc] [DecidableEq Loc] [CommRing R]
  {Slot : Loc → Type} [∀ l, AddCommGroup (Slot l)] [∀ l, Module R (Slot l)]
  {W : Type} [AddCommGroup W] [Module R W]

/-- At marked positions use the signed difference; elsewhere insert the
scaled ideal operator. `scale` can vary over physical locations. -/
def markedInput (scale : Loc → R) (ideal actual : ∀ l, Slot l) (F : Finset Loc) :
    ∀ l, Slot l :=
  F.piecewise (fun l => actual l - scale l • ideal l) (fun l => scale l • ideal l)

/-- Coefficient of one physical realization in the signed term. The
subtracted ideal factors occur precisely at marked but unselected slots. -/
def coefficient (scale : Loc → R) (F S : Finset Loc) : R :=
  ∏ l, if l ∈ S then 1 else if l ∈ F then -scale l else scale l

/-- The subhistory `S` uses physical operations even when the marked term
that generated it fails positivity. The same addresses and modules are
used throughout the expansion. -/
theorem map_markedInput (eval : MultilinearMap (RingHom.id R) Slot W) (scale : Loc → R)
    (ideal actual : ∀ l, Slot l) (F : Finset Loc) :
    eval (markedInput scale ideal actual F) =
      ∑ S ∈ F.powerset, coefficient scale F S • eval (S.piecewise actual ideal) := by
  let base : ∀ l, Slot l :=
    F.piecewise (fun l => -scale l • ideal l) (fun l => scale l • ideal l)
  have he : markedInput scale ideal actual F = F.piecewise (actual + base) base := by
    funext l
    by_cases h : l ∈ F
    · simp [markedInput, base, h, sub_eq_add_neg]
    · simp [markedInput, base, h]
  rw [he, eval.map_piecewise_add]
  apply Finset.sum_congr rfl
  intro S _
  have hs : S.piecewise actual base =
      fun l => (if l ∈ S then 1 else if l ∈ F then -scale l else scale l) •
        (S.piecewise actual ideal) l := by
    funext l
    by_cases hS : l ∈ S
    · simp [hS]
    · by_cases hF : l ∈ F <;> simp [hS, hF, base]
  rw [hs, eval.map_smul_univ, coefficient]
  simp only [RingHom.id_apply]

/-- The coefficients sum to the scalar obtained by replacing every
physical operator by the scalar one. In particular the subtractions do
not increase or otherwise change the total clean mass. -/
theorem sum_coefficient (scale : Loc → R) (F : Finset Loc) :
    (∑ S ∈ F.powerset, coefficient scale F S) =
      ∏ l, if l ∈ F then 1 - scale l else scale l := by
  have h := map_markedInput (MultilinearMap.mkPiAlgebra R Loc R) scale
    (fun _ => (1 : R)) (fun _ => (1 : R)) F
  have hconst (S : Finset Loc) : S.piecewise (fun _ => (1 : R)) (fun _ => 1) = fun _ => 1 := by
    funext l
    by_cases hl : l ∈ S <;> simp [hl]
  rw [MultilinearMap.mkPiAlgebra_apply] at h
  simp only [hconst, MultilinearMap.mkPiAlgebra_apply, prod_const_one, smul_eq_mul, mul_one] at h
  rw [← h]
  apply Finset.prod_congr rfl
  intro l _
  by_cases hl : l ∈ F <;> simp [markedInput, hl, smul_eq_mul]

/-- The clean scalar mass of a family of marked terms. This is the
usual independent fault-set polynomial in the complements of the
ideal scales, irrespective of how the operators in the signed sum
act. -/
def familyMass (scale : Loc → R) (family : Finset (Finset Loc)) : R :=
  ∑ F ∈ family, ∏ l, if l ∈ F then 1 - scale l else scale l

/-- After any linear observation, a marked term whose physical
subhistories share an output gives that output times its scalar mass.
The codomain can be a complete readout law rather than a single event. -/
theorem observe_markedInput {V : Type} [AddCommGroup V] [Module R V]
    (eval : MultilinearMap (RingHom.id R) Slot W) (observe : W →ₗ[R] V)
    (scale : Loc → R) (ideal actual : ∀ l, Slot l) (F : Finset Loc) (value : V)
    (h : ∀ S ⊆ F, observe (eval (S.piecewise actual ideal)) = value) :
    observe (eval (markedInput scale ideal actual F)) =
      (∏ l, if l ∈ F then 1 - scale l else scale l) • value := by
  rw [map_markedInput, map_sum, ← sum_coefficient, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro S hS
  rw [map_smul, h S (Finset.mem_powerset.mp hS)]

/-- For a good family closed under deleting faults, the signed
good part is a scalar multiple of the shared physical output observable. -/
theorem observe_good_sum {V : Type} [AddCommGroup V] [Module R V]
    (eval : MultilinearMap (RingHom.id R) Slot W) (observe : W →ₗ[R] V)
    (scale : Loc → R) (ideal actual : ∀ l, Slot l)
    (good : Finset (Finset Loc)) (value : V)
    (hdown : ∀ F ∈ good, ∀ S ⊆ F, S ∈ good)
    (hgood : ∀ S ∈ good, observe (eval (S.piecewise actual ideal)) = value) :
    observe (∑ F ∈ good, eval (markedInput scale ideal actual F)) =
      familyMass scale good • value := by
  rw [map_sum, familyMass, Finset.sum_smul]
  exact Finset.sum_congr rfl fun F hF =>
    observe_markedInput eval observe scale ideal actual F value
      (fun S hS => hgood S (hdown F hF S hS))

/-- The complete expansion of the original physical operator family
in signed marked terms. -/
theorem map_actual_eq_marked_sum (eval : MultilinearMap (RingHom.id R) Slot W)
    (scale : Loc → R) (ideal actual : ∀ l, Slot l) :
    eval actual = ∑ F : Finset Loc, eval (markedInput scale ideal actual F) := by
  let base : ∀ l, Slot l := fun l => scale l • ideal l
  let delta := actual - base
  have h : actual = delta + base := (sub_add_cancel actual base).symm
  -- Rewrite only the input on the left; the actual branch does not change.
  conv_lhs => rw [h]
  exact eval.map_add_univ delta base

/-- Split the original observed process into a scalar-weighted ideal
readout and the full signed bad remainder. -/
theorem observe_eq_good_add_bad {V : Type} [AddCommGroup V] [Module R V]
    (eval : MultilinearMap (RingHom.id R) Slot W) (observe : W →ₗ[R] V)
    (scale : Loc → R) (ideal actual : ∀ l, Slot l)
    (good : Finset (Finset Loc)) (value : V)
    (hdown : ∀ F ∈ good, ∀ S ⊆ F, S ∈ good)
    (hgood : ∀ S ∈ good, observe (eval (S.piecewise actual ideal)) = value) :
    observe (eval actual) = familyMass scale good • value +
      observe (∑ F ∈ goodᶜ, eval (markedInput scale ideal actual F)) := by
  rw [map_actual_eq_marked_sum eval scale ideal actual, ← sum_add_sum_compl good, map_add,
    observe_good_sum eval observe scale ideal actual good value hdown hgood]

end FTQCLean.SignedExpansion
