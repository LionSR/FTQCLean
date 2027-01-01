/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.SeamGadget

/-!
# The outcome of a joint measurement: a sharper count

In `SeamMeasured.lean` the outcome fails with probability at most
`5 (t₁ + 1) (m + 1) ρ ^ min (t₂ - t₁) (k + 1) (m - k) / (1 - ρ)`. The factor `t₁ + 1` counts the
rounds before the merge. Here the walks are counted with the distance of their first vertex:

* `outcomeSharp_le`: the outcome fails with probability at most
  `5 (m + 1) ρ ^ (t₂ - t₁) / (1 - ρ) ^ 2 + 5 (t₁ + 1) (m + 1) ρ ^ min (k + 1) (m - k) / (1 - ρ)`.

So the **time-like** term does not depend on the number of rounds before the merge. The space-like
term does: an error that flips a logical operator in any round before the merge also flips the
outcome.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT

namespace FowlerCircuit

variable {m T : ℕ} {a b : CheckBasis} {k t₁ t₂ : ℕ}

/-- The distance of a vertex in the past of the seam to the rest of the boundary. -/
def pastDist (m k t₂ : ℕ) (v : ℤ × ℤ × ℤ) : ℕ := min ((t₂ : ℤ) - v.1).toNat (min (k + 1) (m - k))

/-- A geometric sum over the rounds before the merge. -/
theorem sum_pastDist_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (ht : t₁ < t₂) :
    ∑ v ∈ windowVertices m T t₁ k 2, ρ ^ pastDist m k t₂ v ≤
      (m + 1) * (ρ ^ (t₂ - t₁) / (1 - ρ) + (t₁ + 1) * ρ ^ min (k + 1) (m - k)) := by
  have h0 : 0 < 1 - ρ := by linarith
  have hinj : Set.InjOn (fun a : ℕ × ℕ => ((a.1 : ℤ), (k : ℤ) + 1, (a.2 : ℤ)))
      (range (t₁ + 1) ×ˢ range (m + 1) : Finset (ℕ × ℕ)) := by
    rintro ⟨x, y⟩ - ⟨x', y'⟩ - h
    simp only [Prod.mk.injEq] at h ⊢
    omega
  change ∑ v ∈ image _ _, _ ≤ _
  rw [sum_image hinj, sum_product_right]
  have hrow : ∀ y ∈ range (m + 1), ∑ x ∈ range (t₁ + 1),
      ρ ^ pastDist m k t₂ ((x : ℤ), (k : ℤ) + 1, (y : ℤ)) ≤
        ρ ^ (t₂ - t₁) / (1 - ρ) + (t₁ + 1) * ρ ^ min (k + 1) (m - k) := by
    intro y _
    have h1 : ∀ x ∈ range (t₁ + 1), ρ ^ pastDist m k t₂ ((x : ℤ), (k : ℤ) + 1, (y : ℤ)) ≤
        ρ ^ (t₂ - t₁) * ρ ^ (t₁ - x) + ρ ^ min (k + 1) (m - k) := by
      intro x hx
      have hx := mem_range.1 hx
      have h2 : ((t₂ : ℤ) - (x : ℤ)).toNat = (t₂ - t₁) + (t₁ - x) := by omega
      unfold pastDist
      rw [← pow_add, ← h2]
      rcases min_choice ((t₂ : ℤ) - (x : ℤ)).toNat (min (k + 1) (m - k)) with h | h <;> rw [h]
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, div_eq_mul_inv]
    push_cast
    refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
    have h3 := sum_range_reflect (fun i => ρ ^ i) (t₁ + 1)
    simp only [Nat.add_sub_cancel] at h3
    rw [h3]
    rw [range_eq_Ico]
    exact (geom_sum_Ico_le_of_lt_one hρ0 hρ1).trans_eq (by rw [pow_zero, one_div])
  refine (sum_le_sum hrow).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

/-- **The outcome of the joint measurement**, with a time-like term that does not depend on the
number of rounds before the merge. -/
theorem outcomeSharp_le (hab : a ≠ b) (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ m) (ht : t₁ < t₂) {p : ℝ}
    (hp : 0 < p) (hp0 : p < 1 / 980) {w : Finset (seamCircuit b m T k t₁ t₂).Mech → ℝ}
    (hw : IsLocalStochastic w ((seamCircuit b m T k t₁ t₂).faultRate (strength p p)))
    {dec : Decoder (windowProblem a b m T k t₁ t₂)} (hdec : IsWindowDecoder p dec) :
    (eventProb w fun Φ => ((windowProblem a b m T k t₁ t₂).L *ᵥ (F2.indicator Φ +
      dec.decode ((windowProblem a b m T k t₁ t₂).H *ᵥ F2.indicator Φ))) 2 ≠ 0) ≤
      5 * (m + 1) * √(p * 980) ^ (t₂ - t₁) / (1 - √(p * 980)) ^ 2 +
        5 * (t₁ + 1) * (m + 1) * √(p * 980) ^ min (k + 1) (m - k) / (1 - √(p * 980)) := by
  have hρ1 : √(p * 980) < 1 :=
    (Real.sqrt_lt_sqrt (by positivity) (by linarith)).trans_eq Real.sqrt_one
  have h0 : 0 < 1 - √(p * 980) := by linarith
  refine (windowFail_sum_le hab hk1 hk2 ht hp hp0 hw hdec 2 (D := pastDist m k t₂)
    (fun v hv => ?_) fun x hx l hl hend => ?_).trans ?_
  · obtain ⟨⟨t, Y⟩, ht', rfl⟩ := mem_image.1 hv
    have := mem_range.1 (mem_product.1 ht').1
    simp only [pastDist] at this ⊢
    omega
  · have h := sum_bounds hl
    obtain ⟨h1, h2⟩ := hend
    obtain ⟨⟨t, Y⟩, ht', rfl⟩ := mem_image.1 hx
    have ht1 := mem_range.1 (mem_product.1 ht').1
    simp only [windowBoundary, windowSet, seamPast, Matrix.cons_val,
      Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at h1 h2 ht1
    simp only [pastDist]
    omega
  · have h1 := mul_le_mul_of_nonneg_left (sum_pastDist_le (m := m) (T := T) (k := k)
      (Real.sqrt_nonneg _) hρ1 ht) (div_nonneg (by norm_num : (0 : ℝ) ≤ 5) h0.le)
    refine le_trans (le_of_eq ?_) (h1.trans_eq ?_)
    · rw [mul_sum]
      exact sum_congr rfl fun v _ => by ring
    · field_simp

end FowlerCircuit
