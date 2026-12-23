/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.SignedHybrid

/-!
# Signed output error after recursive physical reduction

The bad contribution is an equality of signed outputs. Every nonempty
good coefficient vanishes, since all its subdraws deliver the same
state. Only the normalized output of an executed circuit is treated
as a probability distribution.
-/

open Finset

namespace FTQCLean.AharonovBenOr.SignedClock

open RecordChronology PhysicalClock

noncomputable section

def variation (O : Type) [Fintype O] : Gauge (O → ℝ) where
  size x := ∑ o, |x o|
  nonneg _ := sum_nonneg fun _ _ => abs_nonneg _
  zero := by simp
  add_le x y := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    exact fun o _ => abs_add_le _ _
  zsmul_le z x := by
    simp [zsmul_eq_mul, abs_mul, mul_sum]

variable {O : Type} [Fintype O]

theorem variation_le (a : ℝ) (x y : O → ℝ) (ha : 0 ≤ a) :
    (variation O).size (a • (x - y)) ≤ a * ((variation O).size x + (variation O).size y) := by
  simp only [variation, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, abs_mul, abs_of_nonneg ha,
    ← mul_sum, ← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun o _ => abs_sub _ _) ha

theorem variation_prob {x : O → ℝ} (h : IsProbDist x) : (variation O).size x = 1 := by
  simp only [variation, abs_of_nonneg (h.nonneg _), h.sum_eq_one]

variable {A B V : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [AddCommGroup V] {m r k : ℕ}

theorem classify_mono {F G : Finset (B × Address m r)} (h : F ⊆ G) :
    classify k F ⊆ classify k G := by
  intro i hi
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have he : Labels.Contained (Address.faultLabels (slot _ _ i) F)
      (Address.faultLabels (slot _ _ i) G) := by
    rw [Address.contained_iff]
    simp only [Address.faultLabels, Address.get_label, decide_eq_true_eq]
    exact fun _ ha => h ha
  exact he.bad_mono (mem_filter.mp hi).2

theorem error_expansion (T : (A → Mode) → V) (x : A → Mode)
    (bad : Finset A → Prop) [DecidablePred bad] (hm : ∀ F G, F ⊆ G → bad F → bad G)
    (h₀ : ¬bad ∅) (u : V) (hg : ∀ F, ¬bad F → T (mask x F) = u) :
    T x - u = ∑ F with bad F, paths T x F := by
  have he : (∑ F, paths T x F) = T x := by simpa [inclusive] using total T x
  have hc : ∑ F with ¬bad F, paths T x F = u := by
    rw [sum_eq_single_of_mem ∅ (mem_filter.mpr ⟨mem_univ _, h₀⟩)]
    · exact (coefficients_empty _).trans (hg ∅ h₀)
    · intro F hF hn
      refine coefficients_zero (ne_empty_iff_nonempty.mp hn) fun G hG => ?_
      exact (hg G (fun hb => (mem_filter.mp hF).2 (hm G F hG hb))).trans (hg ∅ h₀).symm
  rw [← he, ← sum_filter_add_sum_filter_not univ bad, hc, add_sub_cancel_right]

theorem readout_le (T : (B × Address m r → Mode) → O → ℝ) (hk : 0 < k)
    {δ : B × Address m r → ℝ} (h : Difference T δ) (hd : ∀ i, 0 ≤ δ i)
    (hδ : ∀ i, 2 * δ i ≤ limit m) (ht : ∀ x, IsProbDist (T x))
    (h₀ : classify k (∅ : Finset (B × Address m r)) = ∅)
    (u : O → ℝ) (hg : ∀ F, classify k F = ∅ → T (mask (fun _ => .actual) F) = u) :
    statDist (T (fun _ => .actual)) u ≤
      (1 / 2) * ((1 + rate m k (limit m) r) ^ Fintype.card B - 1) := by
  have hw := bounded_of_difference T (variation O) h hd (limit_pos m).le zero_le_one hδ
    variation_le (fun x => (variation_prob (ht x)).le)
  have he := error_expansion T (fun _ => .actual) (fun F => (classify k F).Nonempty)
    (fun _ _ hFG hh => hh.mono (classify_mono hFG)) (by simp [h₀]) u
    (fun F hF => hg F (not_nonempty_iff_eq_empty.mp hF))
  change (1 / 2 : ℝ) * (variation O).size (T (fun _ => .actual) - u) ≤ _
  rw [he, ← push_sum _ _ Finset.Nonempty]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [mul_one] using (hw.classify zero_le_one (limit_pos m).le (limit_le m)
    ((limit_gain m hk).trans (by norm_num))).nonempty

end

end FTQCLean.AharonovBenOr.SignedClock
