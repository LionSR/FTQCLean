/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Bound
import FTQCLean.FT.AharonovBenOr.Foundation.SignedRecursiveClock

/-!
# One unit for a boundary symbol and two units for an internal gate
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open SignedClock PhysicalClock RecordChronology

variable {N : Type} {δ : ℝ}

variable [DecidableEq J] {H : Finset J}

def mass (H F : Finset J) := F.card + (F ∩ H).card

theorem size_mass (H F : Finset J) : F.card ≤ mass H F := Nat.le_add_right _ _

theorem mass_size (H F : Finset J) : mass H F ≤ 2 * F.card := by
  rw [mass, two_mul]
  exact Nat.add_le_add_left (card_le_card inter_subset_left) _

theorem mass_mono {R T : Finset J} (h : R ⊆ T) : mass H R ≤ mass H T :=
  Nat.add_le_add (card_le_card h) (card_le_card (inter_subset_inter h (Subset.refl _)))

variable [Fintype J] [AddCommGroup N] {g : Gauge N} {W : Finset J → N}

def Weighted (g : Gauge N) (W : Finset J → N) (H : Finset J) (δ : ℝ) :=
  ∀ S : Finset J, g.size (∑ F with S ⊆ F, W F) ≤ δ ^ mass H S

theorem weigh (h : SignedClock.Bounded g W 1 (δ ^ 2)) (H : Finset J)
    (hδ : 0 ≤ δ) (h₁ : δ ≤ 1) : Weighted g W H δ := by
  intro T
  have hh := h T
  rw [mul_one, ← pow_mul] at hh
  exact hh.trans (pow_le_pow_of_le_one hδ h₁ (mass_size H T))

theorem Weighted.bound (h : Weighted g W H δ) (hδ : 0 ≤ δ) (h₁ : δ ≤ 1) :
    SignedClock.Bounded g W 1 δ := by
  intro T
  rw [mul_one]
  exact (h T).trans (pow_le_pow_of_le_one hδ h₁ (size_mass H T))

theorem Weighted.exact (h : Weighted g W H δ) (C X : Finset J) :
    g.size (∑ F with F ∩ C = X, W F) ≤ ∑ Y ∈ Icc X C, δ ^ mass H Y := by
  rw [sum_inter_eq_eq_sum_Icc]
  refine (g.sum_le _ _).trans (sum_le_sum fun Y _ => ?_)
  refine (g.zsmul_le _ _).trans ?_
  simpa using h Y

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
