/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.Few

/-!
# Selecting the cheaper of power checks and weighted collisions

When the load tends to zero and the logarithmic demand is
subpolynomial in the inverse check fraction, a direct power-check
construction gives a sufficient length of relative size `3/2`.
Taking the smaller of this and the collision length caps its loss
even at extremely low physical noise. No search over codes is
required to select the length.
-/

open Filter Topology Real QCode.PowerChecks

namespace StabCode.Memory

/-- Round the number of steps down. The tail starts one layer later. -/
noncomputable def gridRounds (a m : ℕ) (p ε : ℝ) :=
  ⌊demand m ε / (depth a p - log 12)⌋₊

noncomputable def powerSize (a m : ℕ) (p ε : ℝ) := RateGrid.plan a (gridRounds a m p ε)

noncomputable def cheaperSize (a m : ℕ) (p ε : ℝ) :=
  min (powerSize a m p ε) (roundedSize a m p ε)

variable {α : Type*} {l : Filter α} {A M : α → ℕ} {P E : α → ℝ} {β : ℝ}

/-- The aligned binary grid applies when the number of required
steps grows subpolynomially. This sufficient condition uses just
the logarithmic demand and the load. -/
structure SparseRun (l : Filter α) (A M : α → ℕ) (P E : α → ℝ) : Prop extends
    LongRun l A M P E where
  light : Tendsto (fun i => load (A i) (P i)) l (𝓝 0)
  small : Tendsto (fun i => log (demand (M i) (E i)) / log (A i)) l (𝓝 0)

namespace SparseRun

variable (h : SparseRun l A M P E)

include h

theorem depth_growth : Tendsto (fun i => depth (A i) (P i) - log 12) l atTop :=
  (h.depth_limit h.light).atTop_add (tendsto_const_nhds (x := -log 12))

theorem price_ratio : Tendsto (fun i => penalty (load (A i) (P i)) /
    (depth (A i) (P i) - log 12)) l (𝓝 1) := by
  have hl := (((h.light.sub_const 1).add_const (log 12)).div_atTop h.depth_growth).const_add 1
  rw [add_zero] at hl
  refine hl.congr' ?_
  filter_upwards [h.depth_growth.eventually (eventually_gt_atTop 0)] with i hi
  rw [eq_div_iff hi.ne',add_mul,one_mul,div_mul_cancel₀ _ hi.ne',depth,log_inv,penalty]
  ring

private theorem unrounded :
    Tendsto (fun i => demand (M i) (E i) / (depth (A i) (P i) - log 12)) l atTop := by
  refine (h.many.atTop_mul_pos zero_lt_one h.price_ratio).congr' ?_
  filter_upwards [h.eventual] with i hi
  exact div_mul_div_cancel₀ hi.2.2.2.2.1.ne'

theorem rounds : Tendsto (fun i => gridRounds (A i) (M i) (P i) (E i)) l atTop :=
  tendsto_nat_floor_atTop.comp h.unrounded

theorem rounds_ratio :
    Tendsto (fun i => (gridRounds (A i) (M i) (P i) (E i) : ℝ) /
      (demand (M i) (E i) / penalty (load (A i) (P i)))) l (𝓝 1) := by
  have ht := (tendsto_nat_floor_div_atTop.comp h.unrounded).mul h.price_ratio
  rw [one_mul] at ht
  refine ht.congr' ?_
  filter_upwards [h.depth_growth.eventually (eventually_gt_atTop 0)] with i hi
  simp only [Function.comp_apply,gridRounds]
  field_simp

theorem small_rounds :
    Tendsto (fun i => log (gridRounds (A i) (M i) (P i) (E i)) / log (A i)) l (𝓝 0) := by
  have ha := log_growth h.growth
  refine tendsto_const_nhds.squeeze' h.small ?_ ?_
  · filter_upwards [h.rounds.eventually (eventually_ge_atTop 1),
      ha.eventually (eventually_gt_atTop 0)] with i hi hp
    exact div_nonneg (log_nonneg (by exact_mod_cast hi)) hp.le
  filter_upwards [h.rounds.eventually (eventually_gt_atTop 0),
    ha.eventually (eventually_gt_atTop 0),
    h.depth_growth.eventually (eventually_ge_atTop 1),
    h.precision.eventually (eventually_gt_atTop 0)] with i ht ha hd hz
  have hx : 0 < depth (A i) (P i) - log 12 := by linarith
  apply div_le_div_of_nonneg_right _ ha.le
  apply log_le_log (by positivity)
  exact (Nat.floor_le (div_nonneg hz.le hx.le)).trans (div_le_self hz.le hd)

theorem power_limit : Tendsto (fun i => (powerSize (A i) (M i) (P i) (E i) : ℝ) /
    leadingSize (A i) (M i) (P i) (E i)) l (𝓝 (3 / 2)) := by
  have ht := (RateGrid.growing_cost h.growth h.rounds h.small_rounds).mul h.rounds_ratio
  rw [mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [h.rounds.eventually (eventually_gt_atTop 0)] with i hi
  unfold powerSize leadingSize
  field_simp

/-- Asymptotic cost of choosing the shorter of the two designs.
The converse `LongRun.lower_limit` has leading factor one. -/
theorem cheaper_limit
    (hb : Tendsto (fun i => penalty (load (A i) (P i)) / log ((P i)⁻¹)) l (𝓝 β)) :
    Tendsto (fun i => (cheaperSize (A i) (M i) (P i) (E i) : ℝ) /
      leadingSize (A i) (M i) (P i) (E i)) l (𝓝 (min (3 / 2) (max 1 (2 * β)))) := by
  refine (h.power_limit.min (h.rounded_limit hb)).congr' ?_
  filter_upwards [h.size_pos] with i hi
  rw [cheaperSize,Nat.cast_min,min_div_div_right hi.le]

omit h in
theorem power_works {I D : α → Type*} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] [∀ i, DecidableEq (D i)]
    (hr : SparseRun l A (fun i => Fintype.card (I i)) P E) (schedule : ∀ i, I i → D i) :
    ∀ᶠ i in l, AtDensity (powerSize (A i) (Fintype.card (I i)) (P i) (E i))
      (A i) (schedule i) (P i) (E i) := by
  have ht := hr.rounds.eventually (eventually_ge_atTop 1)
  have hs := RateGrid.small_grid hr.growth (RateGrid.small_extra hr.growth ht hr.small_rounds)
  filter_upwards [hs,ht,hr.growth.eventually (eventually_ge_atTop 16),hr.valid,
    hr.load_range,hr.eventual,hr.depth_growth.eventually (eventually_gt_atTop 0)]
    with i hs ht ha he hu hv hd
  refine RateGrid.works ha ht hs.1 hs.2 hv.2.2.1.le hv.2.2.2.1
    (fits_of_log hv.1 he.1 hu.1 ?_)
  exact ((div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)).le

omit h in
/-- **Joint certificate.** The actual optimum lies between the real
lower bound and the cheaper design, and both integer lengths work. -/
theorem interval {I D : α → Type*} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    [∀ i, Nonempty (I i)] [∀ i, DecidableEq (D i)]
    (hr : SparseRun l A (fun i => Fintype.card (I i)) P E) (schedule : ∀ i, I i → D i) :
    ∀ᶠ i in l,
      let m := Fintype.card (I i)
      let n := minimumBlock (A i) (schedule i) (P i) (E i)
      let u := cheaperSize (A i) m (P i) (E i)
      AtDensity n (A i) (schedule i) (P i) (E i) ∧
      AtDensity u (A i) (schedule i) (P i) (E i) ∧
      lowerSize (A i) m (P i) (E i) ≤ n ∧ n ≤ u := by
  filter_upwards [hr.toLongRun.interval schedule,hr.power_works schedule] with i hi hu
  refine ⟨hi.1,?_,hi.2.2.1,le_min (minimumBlock_spec hu).2 hi.2.2.2⟩
  unfold cheaperSize
  rcases le_total (powerSize _ _ _ _) (roundedSize _ _ _ _) with hle|hle
  · rwa [min_eq_left hle]
  rw [min_eq_right hle]
  exact hi.2.1

end SparseRun

namespace PowerNoise

variable {γ : ℝ}

/-- Power checks win strictly for `γ>4`. In this range the ratio
of the two sufficient lengths tends to `3γ/(4(γ-1))`. -/
theorem power_saving (h : PowerNoise l A P γ) (hr : SparseRun l A M P E)
    (hg : 4 < γ) :
    Tendsto (fun i => (cheaperSize (A i) (M i) (P i) (E i) : ℝ) /
      roundedSize (A i) (M i) (P i) (E i)) l (𝓝 (3 * γ / (4 * (γ - 1)))) ∧
      3 * γ / (4 * (γ - 1)) < 1 := by
  have hγ : 0 < γ := by linarith
  have hγ' : 0 < γ - 1 := by linarith
  have h₁ : 3 / 2 < 2 * ((γ - 1) / γ) := by
    rw [← mul_div_assoc,lt_div_iff₀ hγ]
    linarith
  have h₂ : 1 < 2 * ((γ - 1) / γ) := by linarith
  have hu := hr.cheaper_limit h.crossing
  have hl := hr.rounded_limit h.crossing
  rw [max_eq_right h₂.le,min_eq_left h₁.le] at hu
  rw [max_eq_right h₂.le] at hl
  have ht := hu.div hl (by positivity)
  rw [show 3 / 2 / (2 * ((γ - 1) / γ)) = 3 * γ / (4 * (γ - 1)) by field_simp; ring] at ht
  refine ⟨ht.congr' ?_,(div_lt_one (by positivity)).mpr (by linarith)⟩
  filter_upwards [hr.size_pos] with i hi
  exact div_div_div_cancel_right₀ hi.ne' _ _

/-- Up to `γ=4` the shorter plan has the same leading size as
the collision certificate. -/
theorem collision_leading (h : PowerNoise l A P γ) (hr : SparseRun l A M P E)
    (hg : γ ≤ 4) :
    Tendsto (fun i => (cheaperSize (A i) (M i) (P i) (E i) : ℝ) /
      roundedSize (A i) (M i) (P i) (E i)) l (𝓝 1) := by
  have hγ := h.superlinear
  have h₁ : max 1 (2 * ((γ - 1) / γ)) ≤ 3 / 2 := by
    refine max_le (by norm_num) ?_
    rw [← mul_div_assoc,div_le_iff₀ (by linarith)]
    linarith
  have hu := hr.cheaper_limit h.crossing
  rw [min_eq_right h₁] at hu
  have ht := hu.div (hr.rounded_limit h.crossing) (by positivity)
  rw [div_self (by positivity)] at ht
  refine ht.congr' ?_
  filter_upwards [hr.size_pos] with i hi
  exact div_div_div_cancel_right₀ hi.ne' _ _

end PowerNoise

end StabCode.Memory
