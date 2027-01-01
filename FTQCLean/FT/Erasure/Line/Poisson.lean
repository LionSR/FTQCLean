/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Line.Density
import FTQCLean.FT.Erasure.Line.Refinement

/-!
# Poisson scales and a finite variational formula

One unit pulse, d equal cells per unit, and trigger intensity θ.
A nonempty cell has probability 1−exp(−θ/d). The shifted partition
makes refinement by any integer factor monotone without changing the
bulk survival probability. The continuum rate is the supremum of finite
open-line optimizations with an explicit boundary correction.
-/

open Filter Real PatternLoss
open scoped Topology

namespace HazardLoss.Line

variable {θ : ℝ} {d ℓ : ℕ}

/-- Nonempty-cell probability for independent Poisson counts. -/
noncomputable def poisson (θ : ℝ) (d : ℕ) : ℝ := 1 - exp (-(θ / d))

theorem poisson_bounds (hθ : 0 ≤ θ) (d : ℕ) :
    0 ≤ poisson θ d ∧ poisson θ d ≤ 1 ∧ poisson θ d ≤ θ / d := by
  exact ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))),
    sub_le_self _ (exp_nonneg _), by unfold poisson; linarith only [add_one_le_exp (-(θ / d))]⟩

theorem poisson_density (hθ : 0 ≤ θ) :
    Tendsto (fun d : ℕ => d * poisson θ d) atTop (𝓝 θ) := by
  have h := (tendsto_const_nhds (x := θ) (f := (atTop : Filter ℕ))).div
    ((tendsto_const_div_atTop_nhds_zero_nat θ).const_add 1) (by norm_num)
  rw [add_zero, div_one] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with d hd
    change θ / (1 + θ / d) ≤ d * poisson θ d
    have hx : 0 ≤ θ / d := by positivity
    have he : exp (-(θ / d)) * (1 + θ / d) ≤ 1 := by
      rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one, add_comm]
      exact add_one_le_exp _
    rw [div_le_iff₀ (by positivity)]
    unfold poisson
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) d),
      mul_div_cancel₀ θ (by positivity : (d : ℝ) ≠ 0)]
  filter_upwards [eventually_gt_atTop 0] with d hd
  exact (mul_le_mul_of_nonneg_left (poisson_bounds hθ d).2.2
    (Nat.cast_nonneg _)).trans_eq (mul_div_cancel₀ _ (by positivity))

theorem poisson_survival (hd : 0 < d) (θ : ℝ) :
    (1 - poisson θ d) ^ d = exp (-θ) := by
  rw [poisson, sub_sub_cancel, ← exp_natCast_mul, mul_neg, mul_div_cancel₀ _ (by positivity)]

theorem poisson_limit (hθ : 0 ≤ θ) :
    Tendsto (fun d : ℕ => stabilizerRate d (poisson θ d)) atTop (𝓝 (continuumRate θ)) :=
  rate_density_limit (w := id) tendsto_id (fun d => (poisson_bounds hθ d).1)
    (fun d => (poisson_bounds hθ d).2.1) (poisson_density hθ)

/-- Integer refinement is monotone at fixed Poisson intensity. -/
theorem poisson_refine (hθ : 0 ≤ θ) (hd : 0 < d) (hl : 0 < ℓ) :
    stabilizerRate d (poisson θ d) ≤ stabilizerRate (d * ℓ) (poisson θ (d * ℓ)) := by
  obtain ⟨hp, hp', _⟩ := poisson_bounds hθ (d * ℓ)
  have he : 1 - (1 - poisson θ (d * ℓ)) ^ ℓ = poisson θ d := by
    unfold poisson
    rw [sub_sub_cancel, ← exp_natCast_mul, Nat.cast_mul,
      show ℓ * (-(θ / (d * (ℓ : ℝ)))) = -(θ / d) by field_simp]
  rw [← he]
  exact stabilizerRate_refine (Nat.mul_pos hd hl) le_rfl hp hp'

theorem poisson_le_continuum (hθ : 0 ≤ θ) (hd : 0 < d) :
    stabilizerRate d (poisson θ d) ≤ continuumRate θ := by
  have ht : Tendsto (fun ℓ => d * ℓ) atTop atTop :=
    tendsto_atTop_mono (fun ℓ => Nat.le_mul_of_pos_left ℓ hd) tendsto_id
  exact ge_of_tendsto ((poisson_limit hθ).comp ht)
    ((eventually_gt_atTop 0).mono fun _ hl => poisson_refine hθ hd hl)

/-- A finite lower bound from m sites at resolution d, with no
infinite-volume capacity in its definition. -/
noncomputable def finiteRate (θ : ℝ) (d m : ℕ) : ℝ :=
  advantage m d (poisson θ d) + (2 * exp (-θ) - 1)

/-- **Finite variational formula.** Two integers and a single finite
stabilizer optimization suffice to certify a lower bound. Arbitrarily
accurate bounds occur among these certificates. -/
theorem continuum_variational (hθ : 0 ≤ θ) :
    IsLUB {r | ∃ d m : ℕ, 0 < d ∧ 0 < m ∧ finiteRate θ d m = r} (continuumRate θ) := by
  constructor
  · rintro _ ⟨d, m, hd, hm, rfl⟩
    obtain ⟨hp, hp', _⟩ := poisson_bounds hθ d
    rw [finiteRate, ← poisson_survival hd]
    exact (le_sub_iff_add_le.mp (advantage_le hm hd hp hp')).trans
      (poisson_le_continuum hθ hd)
  intro b hb
  apply le_of_tendsto (poisson_limit hθ)
  filter_upwards [eventually_gt_atTop 0] with d hd
  obtain ⟨hp, hp', _⟩ := poisson_bounds hθ d
  have h := (advantage_limit hd hp hp').add_const (2 * exp (-θ) - 1)
  rw [poisson_survival hd, sub_add_cancel] at h
  exact le_of_tendsto h ((eventually_gt_atTop 0).mono fun m hm => hb ⟨d, m, hd, hm, rfl⟩)

end HazardLoss.Line
