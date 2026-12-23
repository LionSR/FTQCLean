/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Charge.Estimate

/-!
# Canceling coefficients on passing windows without monotonicity of the decisions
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

variable [DecidableEq I] [Fintype I] [AddCommGroup N]

def active (I : Type) : I → Mode := fun _ => .actual

theorem cancellation (T U : (I → Mode) → N) (bad : Finset I → Prop) [DecidablePred bad]
    (he : ∀ F, ¬bad F → ∀ E ⊆ F, T (mask (active I) E) = U (mask (active I) E)) :
    T (active I) - U (active I) =
      (∑ F with bad F, paths T (active I) F) - (∑ F with bad F, paths U (active I) F) := by
  have ht (T : (I → Mode) → N) : (∑ F, paths T (active I) F) = T (active I) := by
    simpa [inclusive] using total T (active I)
  have hc : (∑ F with ¬bad F, paths T (active I) F) =
      ∑ F with ¬bad F, paths U (active I) F :=
    sum_congr rfl fun F hF => coefficients_congr (he F (mem_filter.mp hF).2)
  rw [← ht T, ← ht U, ← sum_filter_add_sum_filter_not univ bad,
    ← sum_filter_add_sum_filter_not univ bad (paths U (active I)), hc, add_sub_add_right_eq_sub]

variable [DecidableEq J] [Fintype J] {H : Finset J} [Fintype O]

theorem Chain.distance (c : Chain m w r H) (wire : J × Address m r → Option I)
    (hw : ReuseLE wire 1) (T U : (I → Mode) → O → ℝ)
    (ht : SignedClock.Bounded (variation O) (paths T (active I)) 1 (strength m w))
    (hu : SignedClock.Bounded (variation O) (paths U (active I)) 1 (strength m w))
    (he : ∀ F, c.coarse wire F = ∅ →
      ∀ E ⊆ F, T (mask (active I) E) = U (mask (active I) E)) :
    statDist (T (active I)) (U (active I)) ≤ amount m w r (Fintype.card J) := by
  change 1 / 2 * (variation O).size (T (active I) - U (active I)) ≤ _
  rw [cancellation T U (fun F => (c.coarse wire F).Nonempty)
    (fun F hF => he F (not_nonempty_iff_eq_empty.mp hF))]
  have hh (X Y : O → ℝ) :
      (variation O).size (X - Y) ≤ (variation O).size X + (variation O).size Y := by
    simpa using variation_le 1 X Y zero_le_one
  have hh' := (hh _ _).trans (add_le_add (c.estimate wire hw ht) (c.estimate wire hw hu))
  exact (mul_le_mul_of_nonneg_left hh' (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (by linarith)

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
