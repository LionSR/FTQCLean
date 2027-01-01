/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Capacity.OuterCode
import FTQCLean.FT.Erasure.Capacity.SparseCapacity
import FTQCLean.Quantum.Channel.Capacity.DiamondCapacity

/-!
# Sparse outer codes at the quantum capacity of a finite channel

Choose the rate and rate gap first. They fix the outer check weights,
degrees and a tolerated residual probability per row. One finite inner
encoder and decoder suffice for all subsequent lengths. The sparse
outer code then supplies growing distance and stretched exponential
reliability in diamond norm, without assuming a flagged inner error.

The sparsity and distance claims concern the outer stabilizer. The
finite inner channels are unrestricted. No efficient synthesis or
runtime guarantee for the quantum decoder is assumed or deduced.
-/

open Finset Filter Real GallagerOuter PatternLoss StabCode IndependentNoise
open scoped Topology

namespace Capacity

variable {m b r t : ℕ} {x R : ℝ}

/-- Fixed outer parameters and explicit finite-size reliability.
One outer encoder and decoder work for every inner channel with
the specified identity weight. -/
theorem exists_robust_outer (hr : 14 ≤ r) (t b : ℕ) :
    ∃ O : OuterCode (Sites r t) b,
      O.code.HasBoundedChecks (r + 14) (r + r) ∧ O.code.DistGE (t + 1) ∧
      payload r * t ^ 2 * b ≤ O.code.numLogical ∧
      ∀ {K : KrausFamily (Fin (2 ^ b)) (Fin (2 ^ b))} {p : ℝ}, K.IsTP → 0 ≤ p →
        p ≤ (blockBudget r / 2) ^ 2 → IdentityBranch K.map (1 - p) →
        ∃ v : ℝ, 1 - v ≤ (size r * t ^ 2 : ℕ) * (1 / 2 : ℝ) ^ (t + 1) ∧
          IdentityBranch (O.decoded K) v := by
  obtain ⟨S, hw, hk, hd⟩ := GallagerOuter.exists_code hr t
  have hp := blockBudget_pos r
  obtain ⟨hp₁, hp₂⟩ := blockBudget_bounds r
  have hq : blockBudget r / 2 ≤ 1 := by linarith
  obtain ⟨F, hg, he⟩ := hw.exists_avoiding_pow hd (by omega) (p := (blockBudget r / 2) ^ 2)
    (by positivity) (by positivity) hq le_rfl (z := 1 / 2) (by linarith)
    (by rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]; exact hp₂)
  obtain ⟨O, ho, hO⟩ := OuterCode.of_avoiding hg b
  refine ⟨O, ?_, ?_, ?_, fun {K p} hK hp₀ hl hb => ?_⟩
  · rw [OuterCode.code, ho]
    exact hw.copies _
  · rw [OuterCode.code, ho]
    exact hd.copies _
  · rw [OuterCode.code, ho, numLogical_copies, Fintype.card_fin, mul_comm _ b]
    exact Nat.mul_le_mul_left b hk
  have hp' : p ≤ 1 := hl.trans (by nlinarith [show 0 ≤ blockBudget r / 2 by positivity])
  obtain ⟨v, hv, hh⟩ := hO hK hp₀ hp' hb
  rw [card_sites] at he
  exact ⟨v, hv.trans ((F.enumerator_mono (fun _ => hp₀) (fun _ => hl)).trans he), hh⟩

/-- Uniformity in the inner channel. Only the two rates determine
the check bounds and the tolerated error. Length-independent inputs
m and b then determine the packing scale. -/
theorem universal_outer (hR : 0 ≤ R) (hx : R < x) :
    ∃ r : ℕ, 14 ≤ r ∧ ∃ p₀ : ℝ, 0 < p₀ ∧
      ∀ {m b : ℕ}, 0 < m → x * m ≤ b →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (t : ℕ) (O : OuterCode (Sites r t) b),
        Fintype.card (Sites r t) * m ≤ n ∧
        O.code.HasBoundedChecks (r + 14) (r + r) ∧ R * n ≤ O.code.numLogical ∧
        c * √n ≤ ↑(t + 1 : ℕ) ∧ O.code.DistGE (t + 1) ∧
        ∀ {K : KrausFamily (Fin (2 ^ b)) (Fin (2 ^ b))} {p : ℝ}, K.IsTP → 0 ≤ p →
          p ≤ p₀ → IdentityBranch K.map (1 - p) →
          ∃ v : ℝ, 1 - v ≤ exp (-(c * √n)) ∧ IdentityBranch (O.decoded K) v := by
  obtain ⟨r, hr, hgap⟩ := exists_outer_margin hR hx
  have hp := blockBudget_pos r
  refine ⟨r, hr, (blockBudget r / 2) ^ 2, by positivity, fun {m b} hm hb => ?_⟩
  obtain ⟨c, hc, hs⟩ := square_packing (Nat.mul_pos (size_pos hr) hm) (hgap hm hb)
  refine ⟨c, hc, ?_⟩
  filter_upwards [hs] with n hn
  obtain ⟨t, hfit, hrate, hdist, herr⟩ := hn
  rw [Nat.mul_right_comm (size r)] at hfit
  obtain ⟨O, hw, hd, hk, hO⟩ := exists_robust_outer hr t b
  rw [Nat.mul_right_comm (payload r)] at hk
  refine ⟨t, O, by rwa [card_sites], hw, hrate.trans (Nat.cast_le.mpr hk), hdist, hd,
    fun {K p} hK hp₀ hl hi => ?_⟩
  obtain ⟨v, hv, hh⟩ := hO hK hp₀ hl hi
  refine ⟨v, hv.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by positivity)).trans
    herr), hh⟩
  exact (Nat.le_mul_of_pos_right _ hm).trans hfit

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty α]
  {N : KrausFamily α β}

/-- At any strictly interior rate the residual probability of a
single fixed binary inner code can be made as small as needed. -/
theorem exists_inner_code (hN : N.IsTP) (hx : 0 < x) (hr : x < quantumCapacity N)
    {p₀ : ℝ} (hp₀ : 0 < p₀) :
    ∃ (m b : ℕ) (C : CapacityCode N m (2 ^ b)) (p : ℝ), 0 < m ∧ 0 < b ∧ x * m ≤ b ∧
      0 ≤ p ∧ p ≤ p₀ ∧ IdentityBranch C.logical.map (1 - p) := by
  obtain ⟨a, ha, hxa⟩ := exists_lt_of_lt_csSup
    (show {a : ℝ | IsAchievableQRate N a}.Nonempty from ⟨0, isAchievableQRate_zero hN⟩) hr
  change IsAchievableQRate N a at ha
  let ε := min ((a - x) / 2) (min (p₀ / 2) (1 / 4))
  have he : 0 < ε := lt_min (by linarith) (lt_min (by positivity) (by norm_num))
  have he₁ : ε ≤ min (p₀ / 2) (1 / 4) := min_le_right _ _
  have he₂ : 2 * ε < 1 := by linarith [he₁.trans (min_le_right _ _)]
  have he₃ : x ≤ a - 2 * ε := by linarith [show ε ≤ (a - x) / 2 from min_le_left _ _]
  obtain ⟨m, ⟨b, hb, C, hC⟩, hm⟩ :=
    ((ha.identity_branch hN he he₂).and (eventually_gt_atTop 0)).exists
  have hb' := (mul_le_mul_of_nonneg_right he₃ (Nat.cast_nonneg m)).trans hb
  have hb₀ : 0 < b := Nat.cast_pos.mp ((mul_pos hx (Nat.cast_pos.mpr hm)).trans_le hb')
  rw [CapacityCode.channel_eq] at hC
  exact ⟨m, b, C, 2 * ε, hm, hb₀, hb', by positivity,
    by linarith [he₁.trans (min_le_left _ _)], hC⟩

/-- **Sparse outer coding at quantum capacity.** One finite inner
code on m uses works for all sufficiently large lengths n. The outer
stabilizer has bounded check weight and degree, distance Ω(√n), and
the composite channel has diamond error at most 2 exp(−c√n). -/
theorem sparse_outer_capacity (hN : N.IsTP) (hR : 0 ≤ R) (hr : R < quantumCapacity N) :
    ∃ (m b r : ℕ) (C : CapacityCode N m (2 ^ b)) (c : ℝ),
      0 < m ∧ 0 < b ∧ 14 ≤ r ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (t : ℕ) (O : OuterCode (Sites r t) b) (hfit : Fintype.card (Sites r t) * m ≤ n),
        O.code.HasBoundedChecks (r + 14) (r + r) ∧ R * n ≤ O.code.numLogical ∧
        c * √n ≤ ↑(t + 1 : ℕ) ∧ O.code.DistGE (t + 1) ∧
        (∃ v : ℝ, 1 - v ≤ exp (-(c * √n)) ∧ IdentityBranch (O.realize C hfit).channel v) ∧
        diamondNorm (LinearMap.id - (O.realize C hfit).channel) ≤ 2 * exp (-(c * √n)) := by
  obtain ⟨x, hx, hx'⟩ := exists_between hr
  obtain ⟨r, hr', p₀, hp₀, ho⟩ := universal_outer hR hx
  obtain ⟨m, b, C, p, hm, hb, hrate, hp, hp', hC⟩ := exists_inner_code hN (hR.trans_lt hx) hx' hp₀
  obtain ⟨c, hc, hs⟩ := ho hm hrate
  refine ⟨m, b, r, C, c, hm, hb, hr', hc, ?_⟩
  filter_upwards [hs] with n hn
  obtain ⟨t, O, hfit, hw, hk, hd, hd', hj⟩ := hn
  obtain ⟨v, hv, hh⟩ := hj (C.isTP_logical hN) hp hp' hC
  rw [← O.realize_channel C hN hfit] at hh
  exact ⟨t, O, hfit, hw, hk, hd, hd', ⟨v, hv, hh⟩,
    ((O.realize C hfit).diamond_of_branch hN (by positivity) hh).trans
      (mul_le_mul_of_nonneg_left hv zero_le_two)⟩

end Capacity
