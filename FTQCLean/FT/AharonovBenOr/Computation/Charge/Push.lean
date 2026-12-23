/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Charge.Region

/-!
# A weighted quadratic contraction for the same signed histories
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

variable [DecidableEq J] [Fintype J]

def Gain (z : J → Rule J m w) (H : Finset J) (K : Finset (J × Fin m)) :=
  ∀ F, 2 * mass H (select z F) ≤ mass K F

variable [AddCommGroup N] {g : Gauge N} {W : Finset (J × Fin m) → N}
    {H : Finset J} {K : Finset (J × Fin m)} {z : J → Rule J m w}

theorem Weighted.push (h : Weighted g W K δ) (hg : Gain z H K)
    (hδ : 0 ≤ δ) (h₁ : δ ≤ 1) :
    Weighted g (SignedClock.push (select z) W) H (4 ^ (w * m) * δ ^ 2) := by
  intro T
  rw [push_sum]
  apply (h.restricted hδ h₁ (window z T) (2 * mass H T) (fun F => T ⊆ select z F)
    (restrict_window z T) (fun F hF => (Nat.mul_le_mul_left 2 (mass_mono hF)).trans (hg F))).trans
  rw [mul_pow, ← pow_mul, ← pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
    ((window_card z T).trans (Nat.mul_le_mul_left _ (size_mass H T)))) (by positivity)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
