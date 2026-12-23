/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reference.Gauge

/-!
# The inclusive diamond estimate for a charged chain
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel SignedClock RecordChronology

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {H : Finset J}

def Complete (T : (I → Mode) → Process X Y) (η : ℝ) :=
  ∀ F, Diamond (inclusive (paths T (active I)) F) (η ^ F.card)

theorem Chain.maps (c : Chain m w r H) (wire : J × Address m r → Option I)
    (hw : ReuseLE wire 1) {T : (I → Mode) → Process X Y} (ht : Complete T (strength m w)) :
    Diamond (∑ F with (c.coarse wire F).Nonempty, paths T (active I) F)
      (amount m w r (Fintype.card J)) := by
  refine complete_bound fun Z _ _ M hm => c.estimate wire hw ?_
  intro F
  rw [mul_one]
  exact (amplified_iff M hm).mpr (ht F Z M)

omit [Fintype J] [DecidableEq J] in
theorem Complete.constant {K : Process X Y} (hk : Diamond K 1)
    (I : Type) [Fintype I] [DecidableEq I] {η : ℝ} (hη : 0 ≤ η) :
    Complete (fun _ : I → Mode => K) η := by
  intro F
  rcases F.eq_empty_or_nonempty with rfl | hf
  · rw [total, card_empty, pow_zero]
    exact hk
  have hh : inclusive (paths (fun _ => K) (active I)) F = 0 := by
    exact sum_eq_zero fun T h => coefficients_zero (hf.mono (mem_filter.mp h).2)
      (fun _ _ => rfl)
  rw [hh]
  simpa only [sub_self] using (Diamond.refl K).mono (pow_nonneg hη F.card)

theorem Chain.comparison (c : Chain m w r H) (wire : J × Address m r → Option I)
    (hw : ReuseLE wire 1) (T : (I → Mode) → Process X Y)
    (ht : Complete T (strength m w)) {K : Process X Y} (hk : Diamond K 1)
    (he : ∀ F, c.coarse wire F = ∅ →
      ∀ E ⊆ F, T (mask (active I) E) = K) :
    Diamond (T (active I) - K) (2 * amount m w r (Fintype.card J)) := by
  rw [cancellation T (fun _ => K) (fun F => (c.coarse wire F).Nonempty)
    (fun F hF => he F (not_nonempty_iff_eq_empty.mp hF)), two_mul]
  exact (c.maps wire hw ht).sub (c.maps wire hw
    (Complete.constant hk I (strength_pos m w).le))

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
