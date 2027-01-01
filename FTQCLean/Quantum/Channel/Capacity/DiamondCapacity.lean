/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Capacity.Expurgation

/-!
# Capacity with a completely positive identity component

Codes approaching unit entanglement fidelity yield codes whose
logical channel is a mixture of the identity with weight approaching
one and an arbitrary residual channel. The cost is at most two qubits
per code, including the rounding to a power-of-two dimension.
Consequently diamond error and entanglement fidelity give identical
sets of achievable rates.
-/

open Matrix Real Finset Filter IndependentNoise KrausFamily
open scoped Topology

namespace Capacity

private theorem filter_amplitude {x y p f : ℝ} (hx : 0 ≤ x) (hy : x ≤ y)
    (hp : 0 ≤ p) (hf : 0 ≤ f) (h : y * p + x * (1 - p) ≤ y * f) :
    y * √p + x * (1 - √p) ≤ y * √f := by
  have hy' := hx.trans hy
  have he : (y * √p + x * (1 - √p)) ^ 2 + x * (y - x) * (1 - √p) ^ 2 =
      y * (y * p + x * (1 - p)) := by
    conv_rhs => rw [← Real.sq_sqrt hp]
    ring
  have hs := (le_add_of_nonneg_right (show 0 ≤ x * (y - x) * (1 - √p) ^ 2 from
    mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hy)) (sq_nonneg _))).trans_eq he
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt hf, sq y, mul_assoc y y]
  exact hs.trans (mul_le_mul_of_nonneg_left h hy')

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {N : KrausFamily α β} {n M d : ℕ} {R p ε : ℝ}

/-- Expurgation with a linear bound on the residual probability. -/
theorem CapacityCode.expurgate (C : CapacityCode N n M) (hN : N.IsTP)
    (hd : 0 < d) (hd' : d ≤ M) (hp : 0 < p) (hp' : p ≤ 1)
    (hf : M * p + ((d : ℝ) - 1) * (1 - p) ≤ M * C.fidelity) :
    ∃ W : CapacityCode N n d, IdentityBranch W.channel p := by
  have hm := hd.trans_le hd'
  let _ : NeZero M := ⟨hm.ne'⟩
  let A := (C.dec.comp (N.tensorPow n)).comp C.enc
  have ha : A.IsTP := (C.isTP_dec.comp (isTP_tensorPow hN n)).comp C.isTP_enc
  have hf' : C.fidelity = entFidelity A.map := by rw [fidelity, channel_eq]
  rw [hf'] at hf
  have hl := filter_amplitude (sub_nonneg.mpr (show (1 : ℝ) ≤ d by exact_mod_cast hd))
    ((sub_le_self _ zero_le_one).trans (Nat.cast_le.mpr hd')) hp.le
    (entFidelity_map_nonneg A) hf
  obtain ⟨E, D, he, hd₀, h⟩ := Capacity.expurgate ha hd (by simpa using hd')
    (Real.sqrt_pos.mpr hp) (Real.sqrt_le_one.mpr hp') (by simpa using hl)
  rw [Real.sq_sqrt hp.le] at h
  have ht : (KrausFamily.single E).IsTP := by rw [isTP_iff_effect_eq_one, effect_single, he]
  refine ⟨⟨C.enc.comp (KrausFamily.single E), D.comp C.dec,
    C.isTP_enc.comp ht, hd₀.comp C.isTP_dec⟩, ?_⟩
  unfold channel
  convert h using 1
  ext ρ : 1
  simp only [A, LinearMap.comp_apply, KrausFamily.map_comp]

private theorem binary_dimension (hM : 0 < M) :
    ∃ b : ℕ, 2 ^ b ≤ M ∧ 2 * ((2 : ℝ) ^ b - 1) ≤ M ∧ logb 2 M ≤ b + 2 := by
  let b := Nat.log 2 M
  have hb : 2 ^ b ≤ M := Nat.pow_log_le_self _ hM.ne'
  refine ⟨b - 1, (Nat.pow_le_pow_right (by decide) (Nat.sub_le b 1)).trans hb, ?_, ?_⟩
  · rcases b.eq_zero_or_pos with h | h
    · simp [h]
    have he : 2 * 2 ^ (b - 1) ≤ M := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel h]
      exact hb
    refine le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) zero_le_two) ?_
    exact_mod_cast he
  have he : logb 2 M < ((b + 1 : ℕ) : ℝ) := by
    have hh := Real.logb_lt_logb (b := 2) (by norm_num) (Nat.cast_pos.mpr hM)
      (show (M : ℝ) < 2 ^ (b + 1) by exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) M)
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hh
  refine he.le.trans ?_
  exact_mod_cast (show b + 1 ≤ b - 1 + 2 by omega)

/-- The binary subcode loses at most two qubits per block. -/
theorem CapacityCode.binary_branch (C : CapacityCode N n M) (hN : N.IsTP)
    (he : 0 ≤ ε) (he' : 2 * ε < 1) (hf : 1 - ε ≤ C.fidelity) :
    ∃ b : ℕ, logb 2 M ≤ b + 2 ∧
      ∃ W : CapacityCode N n (2 ^ b), IdentityBranch W.channel (1 - 2 * ε) := by
  have hm : 0 < M := by
    by_contra! hz
    have hz' : C.fidelity = 0 := by
      rw [fidelity, channel_eq, entFidelity_map, Fintype.card_fin]
      simp [Nat.eq_zero_of_le_zero hz]
    linarith
  obtain ⟨b, hb, hb', hl⟩ := binary_dimension hm
  refine ⟨b, hl, C.expurgate hN (by positivity) hb (by linarith) (by linarith) ?_⟩
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg M),
    mul_le_mul_of_nonneg_right hb' he]

/-- Every interior rate is available on binary registers with a fixed
identity component arbitrarily close to one. -/
theorem IsAchievableQRate.identity_branch (hN : N.IsTP) (h : IsAchievableQRate N R)
    (he : 0 < ε) (he' : 2 * ε < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ b : ℕ, (R - 2 * ε) * n ≤ b ∧
      ∃ C : CapacityCode N n (2 ^ b), IdentityBranch C.channel (1 - 2 * ε) := by
  obtain ⟨n₀, hn⟩ := h ε he
  filter_upwards [eventually_ge_atTop n₀, eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2 / ε))]
    with n h₁ h₂ h₃
  obtain ⟨M, hr, C, hf⟩ := hn n h₁
  obtain ⟨b, hb, hl⟩ := C.binary_branch hN he.le he' hf
  rw [le_div_iff₀ (by positivity)] at hr
  exact ⟨b, by linarith only [hr, hb, (div_le_iff₀ he).mp h₃], hl⟩

theorem IsAchievableQRate.diamond (hN : N.IsTP) (h : IsAchievableQRate N R) :
    IsAchievableQRateDiamond N R := by
  intro ε hε
  let δ := min (ε / 4) (1 / 4)
  have hd : 0 < δ := by unfold δ; positivity
  have he : 2 * δ < 1 := by linarith [show δ ≤ 1 / 4 from min_le_right _ _]
  have hr : 4 * δ ≤ ε := by linarith [show δ ≤ ε / 4 from min_le_left _ _]
  apply eventually_atTop.mp
  filter_upwards [h.identity_branch hN hd he, eventually_gt_atTop 0] with n hn hn₀
  obtain ⟨b, hb, C, hC⟩ := hn
  refine ⟨2 ^ b, ?_, C, ?_⟩
  · rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (by linarith : R - ε ≤ R - 2 * δ)
      (Nat.cast_nonneg n)).trans hb
  rw [CapacityCode.channel_eq] at hC ⊢
  exact (hC.diamond_le ((C.isTP_dec.comp (isTP_tensorPow hN n)).comp C.isTP_enc)).trans
    (by linarith)

/-- **Equivalence of the quantum capacities** for arbitrary finite
channels. Neither encoder nor decoder needs shared randomness. -/
theorem quantumCapacityDiamond_eq [Nonempty α] (hN : N.IsTP) :
    quantumCapacityDiamond N = quantumCapacity N := by
  have he : {r | IsAchievableQRateDiamond N r} = {r | IsAchievableQRate N r} :=
    Set.ext fun _ => ⟨(IsAchievableQRateDiamond.isAchievableQRate hN ·),
      (IsAchievableQRate.diamond hN ·)⟩
  exact congrArg sSup he

end Capacity
