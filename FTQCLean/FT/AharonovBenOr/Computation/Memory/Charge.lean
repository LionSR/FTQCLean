/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.SignedRecursiveClock
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Symbols

/-!
# Restricting a signed inclusive bound to one family of occurrences
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

open SignedClock RecordChronology

variable {Z : Type} [AddCommGroup Z] {g : Gauge Z} {c δ ρ σ : ℝ}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {W : Finset I → Z} {P : Finset J → Prop}

open Classical in
/-- Inclusive control of signed weights is sufficient for a bound on
the selected event. The definition does not use a probability law. -/
def Charge (P : Finset J → Prop) (δ ρ : ℝ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] (g : Gauge V) (W : Finset J → V) {b : ℝ},
    0 ≤ b → Bounded g W b δ → g.size (∑ F with P F, W F) ≤ ρ * b

omit [DecidableEq I] in
open Classical in
theorem Charge.on_key (h : Charge P δ ρ) (key : Finset I → Finset J)
    (test : Finset I → Prop) [DecidablePred test] (hc : 0 ≤ c)
    (hw : ∀ S : Finset J,
      g.size (∑ F with S ⊆ key F ∧ test F, W F) ≤ δ ^ S.card * c) :
    g.size (∑ F with P (key F) ∧ test F, W F) ≤ ρ * c := by
  let V F := if test F then W F else 0
  have he (R : Finset J → Prop) [DecidablePred R] :
      (∑ T with R T, push key V T) = ∑ F with R (key F) ∧ test F, W F := by
    rw [push_sum, ← filter_filter]
    exact (sum_filter _ _).symm
  rw [← he P]
  refine h _ g _ hc fun S => ?_
  rw [he (fun T => S ⊆ T)]
  exact hw S

def cut (f : J ↪ I) (F : Finset I) : Finset J := univ.filter fun j => f j ∈ F

omit [Fintype I] [DecidableEq J] in
theorem cut_iff (f : J ↪ I) (F : Finset I) (S : Finset J) :
    S ⊆ cut f F ↔ S.map f ⊆ F := by
  constructor
  · intro h i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    exact (mem_filter.mp (h hj)).2
  exact fun h j hj => mem_filter.mpr ⟨mem_univ _, h (mem_map.mpr ⟨j, hj, rfl⟩)⟩

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem cut_card (f : J ↪ I) (S : Finset J) (a : Finset I) (hd : ∀ j, f j ∉ a) :
    (S.map f ∪ a).card = S.card + a.card := by
  rw [card_union_of_disjoint, card_map]
  apply disjoint_left.mpr
  intro i hi
  obtain ⟨j, _, rfl⟩ := mem_map.mp hi
  exact hd j

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
