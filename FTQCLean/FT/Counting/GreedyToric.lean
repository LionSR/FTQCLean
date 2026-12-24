/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricErasure
import FTQCLean.FT.Counting.GreedyTail

/-!
# The greedy matching decoder of the toric code

The general theorems on the greedy decoder for the `L × L` toric code, `L ≥ 2`, with all
hypotheses proved: every vertex has at most `4` edges and at most `9 r ^ 2` vertices within
distance `r ≥ 1`, and the `Z` distance is `L`.

* `toric_greedyRadius_bounds`: the least weight of a `Z` error on which greedy can fail lies between
  `(L/2) ^ log_3 2` and `3 (L/2) ^ log_3 2`.
* `toric_prob_greedy_fail_le`: under local stochastic `Z` errors of rate `p < 1 / 36864`, with
  perfect syndromes, greedy fails with probability at most
  `L ^ 2 (36864 p) ^ ((L/2) ^ log_3 2) / (1 - 36864 p)`.
* `toric_prob_greedy_fail_ge`: for independent `Z` errors of rate `p` the probability is at least
  `p ^ (3 (L/2) ^ log_3 2)`.

Compare Yoshida, Lake and Yamasaki, arXiv:2602.20238, Theorem 3, for the rotated surface code
under circuit-level noise, with an unspecified exponent `η > 0` in place of `log_3 2`. Circuit-level
noise and repeated syndrome measurement are not treated here.
-/

open Finset Peeling GreedyMatching

namespace Toric

variable {L : ℕ}

theorem card_edgesAt_le (u : Site L) : #(edgesAt toricEnds u) ≤ 4 := by
  classical
  refine (card_le_card (t := {.inl u, .inl (finRotate L u.1, u.2), .inr u,
    .inr (u.1, (finRotate L).symm u.2)}) fun e he => ?_).trans card_le_four
  obtain ⟨v, hv⟩ := (mem_filter.1 he).2
  simp only [mem_insert, mem_singleton]
  rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> rcases hv with hv | hv <;>
    simp only [toricEnds, Prod.mk.injEq] at hv
  · exact Or.inl (by rw [← hv.1])
  · refine Or.inr (Or.inl ?_)
    rw [← hv.2]
    simp only [Equiv.apply_symm_apply]
  · exact Or.inr (Or.inr (Or.inl (by rw [← hv.1])))
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [← hv.2]
    simp only [Equiv.symm_apply_apply]

theorem exists_zpow_of_walk {u v : Site L} {l : List (Edge L)} (h : Walk toricEnds u v l) :
    ∃ a b : ℤ, |a| ≤ l.length ∧ |b| ≤ l.length ∧
      v = ((finRotate L ^ a) u.1, (finRotate L ^ b) u.2) := by
  induction h with
  | nil u => exact ⟨0, 0, by simp, by simp, by simp⟩
  | @cons e u w v l he _ ih =>
    obtain ⟨a, b, ha, hb, rfl⟩ := ih
    have key : ∃ c d : ℤ, |c| ≤ 1 ∧ |d| ≤ 1 ∧
        w = ((finRotate L ^ c) u.1, (finRotate L ^ d) u.2) := by
      rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> rcases he with he | he <;>
        simp only [toricEnds, Prod.mk.injEq] at he <;> obtain ⟨rfl, rfl⟩ := he
      · exact ⟨-1, 0, by simp, by simp, by simp [Equiv.Perm.inv_def]⟩
      · exact ⟨1, 0, by simp, by simp, by
          simp only [zpow_one, zpow_zero, Equiv.apply_symm_apply, Equiv.Perm.coe_one, id_eq]⟩
      · exact ⟨0, 1, by simp, by simp, by simp⟩
      · exact ⟨0, -1, by simp, by simp, by
          simp only [zpow_neg, zpow_one, zpow_zero, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
            Equiv.Perm.coe_one, id_eq]⟩
    obtain ⟨c, d, hc, hd, rfl⟩ := key
    refine ⟨a + c, b + d, ?_, ?_, ?_⟩
    · have := abs_add_le a c
      push_cast [List.length_cons]
      omega
    · have := abs_add_le b d
      push_cast [List.length_cons]
      omega
    · simp [zpow_add]

theorem card_ball_le (u : Site L) {r : ℕ} (hr : 1 ≤ r) :
    (#(ball toricEnds (fun _ => False) u r) : ℝ) ≤ 9 * (r : ℝ) ^ 2 := by
  classical
  have h1 : #(ball toricEnds (fun _ => False) u r) ≤ (2 * r + 1) * (2 * r + 1) := by
    refine (card_le_card (t := (Icc (-r : ℤ) r ×ˢ Icc (-r : ℤ) r).image fun x =>
      ((finRotate L ^ x.1) u.1, (finRotate L ^ x.2) u.2)) fun v hv => ?_).trans
      (card_image_le.trans ?_)
    · obtain ⟨l, hl, hlr⟩ := (mem_filter.1 hv).2
      obtain ⟨a, b, ha, hb, rfl⟩ := exists_zpow_of_walk hl.walk
      have hlr' : (l.length : ℤ) ≤ r := by exact_mod_cast hlr
      refine mem_image.2 ⟨(a, b), ?_, rfl⟩
      rw [mem_product, mem_Icc, mem_Icc]
      exact ⟨abs_le.1 (ha.trans hlr'), abs_le.1 (hb.trans hlr')⟩
    · rw [card_product, Int.card_Icc]
      refine Nat.mul_le_mul ?_ ?_ <;> omega
  have h2 : (2 * r + 1) * (2 * r + 1) ≤ 9 * r ^ 2 := by nlinarith
  exact_mod_cast h1.trans h2

theorem toric_mem_of_card_lt (hL : 2 ≤ L) (w : Edge L → F2)
    (hw : relBd toricEnds (fun _ => False) w = 0) (h : #(univ.filter (w · ≠ 0)) < L) :
    w ∈ (toricCode L hL).C_Z := by
  have hd : (toricCode L hL).ZDistGE L :=
    CSSCode.le_zDistance_iff.mp (by rw [zDistance_toricCode])
  rw [relBd_toricEnds] at hw
  exact hd w ((mem_dual_xStabilizers_iff hL w).2 hw) h

/-- A shortest nontrivial cycle of the toric code. -/
theorem exists_logical (hL : 2 ≤ L) : ∃ w : Edge L → F2,
    relBd toricEnds (fun _ => False) w = 0 ∧ #(univ.filter (w · ≠ 0)) = L ∧
      w ∉ (toricCode L hL).C_Z := by
  have hnot : ¬ (toricCode L hL).ZDistGE (L + 1) := by
    rw [← CSSCode.le_zDistance_iff, zDistance_toricCode, Nat.cast_le]
    omega
  simp only [CSSCode.ZDistGE, not_forall] at hnot
  obtain ⟨w, hw, hwL, hwS⟩ := hnot
  have hw0 : relBd toricEnds (fun _ => False) w = 0 := by
    rw [relBd_toricEnds]
    exact (mem_dual_xStabilizers_iff hL w).1 hw
  exact ⟨w, hw0, le_antisymm (Nat.lt_succ_iff.1 hwL)
    (not_lt.1 fun h => hwS (toric_mem_of_card_lt hL w hw0 h)), hwS⟩

/-- **The greedy decoder of the toric code has effective distance `Θ(L ^ log_3 2)`**: the least
weight of a `Z` error on which it can fail lies between `(L/2) ^ log_3 2` and
`3 (L/2) ^ log_3 2`. -/
theorem toric_greedyRadius_bounds (hL : 2 ≤ L) :
    ((L : ℝ) / 2) ^ Real.logb 3 2 ≤
        greedyRadius toricEnds (fun _ => False) (toricCode L hL).C_Z ∧
      (greedyRadius toricEnds (fun _ => False) (toricCode L hL).C_Z : ℝ) ≤
        3 * ((L : ℝ) / 2) ^ Real.logb 3 2 := by
  obtain ⟨w, hw0, hcard, hwS⟩ := exists_logical hL
  obtain ⟨-, h1, h2⟩ := greedyRadius_bounds (toric_mem_of_card_lt hL) hw0 hcard hwS
    (Or.inl fun _ h => h)
  exact ⟨h1 fun _ h => h, h2⟩

open Classical in
/-- **Threshold theorem for the greedy decoder of the toric code**, with exponent
`(L/2) ^ log_3 2`, for local stochastic `Z` errors of rate `p < 1 / 36864` and perfect syndromes. -/
theorem toric_prob_greedy_fail_le (hL : 2 ≤ L) {w : Finset (Edge L) → ℝ} {p : ℝ}
    (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : 36864 * p < 1) :
    ∑ Φ with Fails toricEnds (fun _ => False) (toricCode L hL).C_Z Φ, w Φ ≤
      (L : ℝ) ^ 2 * (36864 * p) ^ (((L : ℝ) / 2) ^ Real.logb 3 2) / (1 - 36864 * p) := by
  have hK : rateConst 9 2 4 = 36864 := by norm_num [rateConst]
  have := prob_greedy_fail_le_closed (Λ := 9) (D := 2) (Δ := 4) (fun _ h => h) hL
    (toric_mem_of_card_lt hL) (by norm_num) card_edgesAt_le
    (fun u r hr => card_ball_le u hr) h hp0 (by rwa [hK])
  rw [hK] at this
  simpa [sq] using this

open Classical in
/-- **The exponent is exact**: under independent `Z` errors of rate `p` the greedy decoder fails, on
some error inside the set of faults, with probability at least `p ^ (3 (L/2) ^ log_3 2)`. -/
theorem toric_prob_greedy_fail_ge (hL : 2 ≤ L) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    p ^ (3 * ((L : ℝ) / 2) ^ Real.logb 3 2) ≤
      ∑ Φ with Fails toricEnds (fun _ => False) (toricCode L hL).C_Z Φ,
        faultWeight (fun _ => p) Φ := by
  obtain ⟨w, hw0, hcard, hwS⟩ := exists_logical hL
  exact prob_greedy_fail_ge (toric_mem_of_card_lt hL) hw0 hcard hwS (Or.inl fun _ h => h) hp0 hp1

end Toric
