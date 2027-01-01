/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.PowerNoise

/-!
# Concrete storage scaling laws

One stage already realizes the inverse-square cost at the edge of
the allowed noise range. At smaller physical noise `a⁻²` and error
budget `2⁻ᵃ` we need asymptotically `a²` physical qubits at rate
`1 - 1/a`. These are limits of the true optimum over codes.
-/

open StabCode.Memory Filter Topology Real

namespace MemoryScaleTests

private def stage (_ : ℕ) : Unit → Unit := id

private theorem polynomial : PowerNoise atTop id (fun a : ℕ => 1 / (a : ℝ) ^ 2) 2 := by
  refine ⟨tendsto_id,?_,?_,by norm_num⟩
  · filter_upwards [eventually_gt_atTop 0] with i hi using by positivity
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with i hi
  have h := log_pos (by exact_mod_cast hi : (1 : ℝ) < i)
  simp only [id_eq,one_div,inv_inv,log_pow,Nat.cast_ofNat,mul_div_cancel_right₀ _ h.ne']

private theorem precision :
    Tendsto (fun a : ℕ => demand 1 (1 / 2 ^ a) / log a) atTop atTop := by
  have ht : Tendsto (fun i : ℕ => log i / i) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop,?_⟩
    filter_upwards [eventually_gt_atTop 1] with i hi
    change (0 : ℝ) < log i / i
    exact div_pos (log_pos (by exact_mod_cast hi : (1 : ℝ) < i)) (by positivity)
  have h := (tendsto_inv_nhdsGT_zero.comp ht).atTop_mul_const (log_pos
    (by norm_num : (1 : ℝ) < 2))
  refine h.congr' (Eventually.of_forall fun i => ?_)
  simp [demand,log_pow,div_mul_eq_mul_div]

/-- One physical site out of `a` may be spent on redundancy. -/
theorem square :
    Tendsto (fun a : ℕ => (minimumBlock a (id : Unit → Unit) (1 / (a : ℝ) ^ 2) (1 / 2 ^ a) : ℝ) /
      (a : ℝ) ^ 2) atTop (𝓝 1) := by
  have hh := polynomial.optimal stage (by norm_num)
    (E := fun a => 1 / 2 ^ a) (by
      filter_upwards [eventually_gt_atTop 1] with a ha
      exact ⟨by positivity,one_div_lt_one_div_of_lt (by norm_num) (by
        simpa using pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) ha)⟩)
    (by simpa using precision)
  have h := hh.mul_const (log 2)
  have hp := log_pos (by norm_num : (1 : ℝ) < 2)
  rw [show 1 / (((2 : ℝ) - 1) * log 2) * log 2 = 1 by field_simp; ring] at h
  refine h.congr' (Eventually.of_forall fun a => ?_)
  simp only [id_eq,stage,Fintype.card_unit,demand,Nat.cast_one,one_div,inv_inv,log_pow]
  field_simp

noncomputable def near (a : ℕ) :=
  (1 - 1 / √(unitChecks a)) / unitSites a

private theorem near_load :
    ∀ᶠ a in atTop, load a (near a) = 1 - 1 / √(unitChecks a) := by
  filter_upwards [eventually_ge_atTop 16] with i hi
  have := (unitChecks_range hi).1
  exact mul_div_cancel₀ _ (by unfold unitSites; positivity)

private theorem approaching :
    HighRate atTop id near ∧ Tendsto (fun a => load a (near a)) atTop (𝓝 1) := by
  have ht : Tendsto (fun a => (unitChecks a : ℝ)) atTop atTop := unitChecks_tendsto tendsto_id
  have hs := Real.tendsto_sqrt_atTop.comp ht
  have hl : Tendsto (fun a => load a (near a)) atTop (𝓝 1) := by
    have h := (hs.const_div_atTop 1).const_sub 1
    rw [sub_zero] at h
    exact h.congr' (near_load.mono fun _ hi => hi.symm)
  refine ⟨⟨tendsto_id,?_,?_⟩,hl⟩
  · exact (hl.eventually_const_lt zero_lt_one).mono fun _ hi =>
      pos_of_mul_pos_right hi (Nat.cast_nonneg _)
  refine hs.congr' ?_
  filter_upwards [near_load,ht.eventually (eventually_gt_atTop 0)] with i hi hp
  simp only [Function.comp_apply,id_eq,hi,sub_sub_cancel,← div_eq_mul_one_div]
  rw [eq_div_iff (by positivity),mul_self_sqrt hp.le]

/-- Taking a load shortfall `1/√u` with `u` nominal checks per
step costs a factor asymptotic to `2u` in the block length. -/
theorem critical :
    Tendsto (fun a : ℕ => (minimumBlock a (id : Unit → Unit) (near a) (near a / 4) : ℝ) /
      (unitChecks a * (unitSites a * demand 1 (near a / 4)))) atTop (𝓝 2) := by
  obtain ⟨h,hl⟩ := approaching
  have ht := h.critical stage (E := fun a => near a / 4) (by
    filter_upwards [h.positive,
      (tendsto_nhds_of_tendsto_nhdsWithin h.noise).eventually_lt_const zero_lt_one] with i hi hp
    simp only [Fintype.card_unit,Nat.cast_one]
    exact ⟨by positivity,by linarith,by linarith⟩) hl
  refine ht.congr' ?_
  filter_upwards [near_load] with i hi
  simp only [id_eq,stage,Fintype.card_unit,hi,sub_sub_cancel,div_pow,one_pow,sq_sqrt
    (Nat.cast_nonneg _),← div_eq_mul_one_div,div_div]

end MemoryScaleTests
