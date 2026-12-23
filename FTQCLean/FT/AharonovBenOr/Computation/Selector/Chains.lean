/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Headline
import FTQCLean.FT.AharonovBenOr.Computation.Charge.Mass
import FTQCLean.FT.AharonovBenOr.Computation.Charge.Cancellation

/-!
# Testing two signed trajectories through a common selector projection
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

open PhysicalClock SignedClock RecordChronology

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {φ : Finset I → Finset J} {δ η μ : ℝ}

variable [Fintype L] [DecidableEq L] {U : Finset L} {Z : Type} [AddCommGroup Z]

theorem Converts.estimate (h : Converts φ δ (Seam.strength m w)) (c : Seam.Chain m w r U)
    (wire : L × Address m r → Option J) (hw : ReuseLE wire 1)
    {g : Gauge Z} {W : Finset I → Z} (hp : Bounded g W 1 δ) :
    g.size (∑ F with (c.coarse wire (φ F)).Nonempty, W F) ≤
      Seam.amount m w r (Fintype.card L) := by
  have hh := c.estimate wire hw (h Z g W zero_le_one hp)
  rw [push_sum] at hh
  exact hh

variable [Fintype O]

theorem Converts.distance (h : Converts φ δ (Seam.strength m w))
    (c : Seam.Chain m w r U) (wire : L × Address m r → Option J)
    (hw : ReuseLE wire 1) (T U : (I → Mode) → O → ℝ)
    (ht : SignedClock.Bounded (variation O) (paths T (Seam.active I)) 1 δ)
    (hu : SignedClock.Bounded (variation O) (paths U (Seam.active I)) 1 δ)
    (he : ∀ F, c.coarse wire (φ F) = ∅ →
      ∀ E ⊆ F, T (mask (Seam.active I) E) = U (mask (Seam.active I) E)) :
    statDist (T (Seam.active I)) (U (Seam.active I)) ≤ Seam.amount m w r (Fintype.card L) := by
  change 1 / 2 * (variation O).size (T (Seam.active I) - U (Seam.active I)) ≤ _
  rw [Seam.cancellation T U (fun F => (c.coarse wire (φ F)).Nonempty)
    (fun F hF => he F (not_nonempty_iff_eq_empty.mp hF))]
  have hh (X Y : O → ℝ) :
      (variation O).size (X - Y) ≤ (variation O).size X + (variation O).size Y := by
    simpa using variation_le 1 X Y zero_le_one
  have hh' := (hh _ _).trans (add_le_add (h.estimate c wire hw ht) (h.estimate c wire hw hu))
  exact (mul_le_mul_of_nonneg_left hh' (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (by linarith)

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
