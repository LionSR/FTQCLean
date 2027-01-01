/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.Run

/-!
# Optimal block length at high rate

New asymptotic storage law under local-stochastic Pauli noise with
perfect syndromes. The infimum ranges over actual nonempty stabilizer
codes and joint decoders. The upper certificate attains the optimum to
leading order in a range which includes all fixed positive subcritical
loads, and loads approaching one outside the constant-width uncertainty
in the number of checks per step.
-/

open Filter Real Topology

namespace StabCode.Memory

variable {α : Type*} {l : Filter α} {A M : α → ℕ} {P E : α → ℝ} {β c : ℝ}

/-- A positive limiting load makes the number of required steps
diverge automatically in the nontrivial reliability regime. -/
theorem HighRate.long_run (h : HighRate l A P)
    (he : ∀ᶠ i in l, 0 < E i ∧ E i < 1 / 2 ∧ 2 * E i < M i * P i)
    (hc : 0 < c) (hr : Tendsto (fun i => load (A i) (P i)) l (𝓝 c)) :
    LongRun l A M P E := by
  have hz := h.precision_of_budget (he.mono fun _ hi => ⟨hi.1,hi.2.2⟩)
  have ht : Tendsto (fun i => penalty (load (A i) (P i))) l (𝓝 (penalty c)) :=
    (((hr.log hc.ne').neg).sub_const 1).add hr
  refine ⟨h,he,?_⟩
  have ha : 0 < |penalty c| + 1 := by positivity
  refine tendsto_atTop_mono' l ?_ (hz.atTop_div_const ha)
  filter_upwards [h.load_range,hz.eventually (eventually_gt_atTop 0),
    ht.eventually_lt_const (show penalty c < |penalty c| + 1 from
      (le_abs_self _).trans_lt (lt_add_one _))] with i hi hu hb
  exact div_le_div_of_nonneg_left hu.le (penalty_pos hi.1 hi.2) hb.le

/-- Any positive limiting subcritical load is inside the regime
of the scaling theorem. -/
theorem highRate_of_load (ha : Tendsto A l atTop)
    (hc : 0 < c) (hc' : c < 1) (hr : Tendsto (fun i => load (A i) (P i)) l (𝓝 c)) :
    HighRate l A P := by
  have ht := unitChecks_tendsto ha
  refine ⟨ha,?_,ht.atTop_mul_pos (sub_pos.mpr hc') (hr.const_sub 1)⟩
  exact (hr.eventually_const_lt hc).mono fun _ hi =>
    pos_of_mul_pos_right hi (Nat.cast_nonneg _)

variable {I D : α → Type*} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
  [∀ i, Nonempty (I i)] [∀ i, DecidableEq (D i)]

/-- The actual optimum for a given stage assignment and its finite
upper certificate. Both use whole-register risk. -/
theorem LongRun.interval
    (h : LongRun l A (fun i => Fintype.card (I i)) P E)
    (schedule : ∀ i, I i → D i) :
    ∀ᶠ i in l, let m := Fintype.card (I i)
                let n := minimumBlock (A i) (schedule i) (P i) (E i)
                let u := roundedSize (A i) m (P i) (E i)
                AtDensity n (A i) (schedule i) (P i) (E i) ∧
                AtDensity u (A i) (schedule i) (P i) (E i) ∧
                lowerSize (A i) m (P i) (E i) ≤ n ∧ n ≤ u := by
  filter_upwards [h.valid,h.eventual,h.growth.eventually (eventually_ge_atTop 16),
    h.step_noise h.upper] with i hi hu ha hp
  have hw : 4 ≤ Nat.log 2 (A i) := Nat.le_log_of_pow_le (by decide) ha
  have h₁ := collision_plan_works (schedule i) hw (by omega : 1 < A i)
    (Nat.lt_pow_succ_log_self (by decide) _).le hp.2.1 hp.2.2 hi.1 (by linarith [hi.2.1])
  obtain ⟨h₂,h₃⟩ := minimumBlock_spec h₁
  exact ⟨h₂,h₁,h₂.entropy_cost hw (Nat.pow_log_le_self _ (by omega))
    hp.2.1 hu.2.2.2.1 hi.1 hi.2.1 hi.2.2 hu.2.1,h₃⟩

/-- **Optimal length.** As long as the collision exponent does not
limit the construction, both the true minimum and the rounded plan
are asymptotic to `leadingSize`. -/
theorem LongRun.optimal
    (h : LongRun l A (fun i => Fintype.card (I i)) P E)
    (schedule : ∀ i, I i → D i)
    (hb : Tendsto (fun i => penalty (load (A i) (P i)) / log ((P i)⁻¹)) l (𝓝 β))
    (hβ : 2 * β ≤ 1) :
    Tendsto (fun i => (minimumBlock (A i) (schedule i) (P i) (E i) : ℝ) /
      leadingSize (A i) (Fintype.card (I i)) (P i) (E i)) l (𝓝 1) ∧
    Tendsto (fun i => (roundedSize (A i) (Fintype.card (I i)) (P i) (E i) : ℝ) /
      leadingSize (A i) (Fintype.card (I i)) (P i) (E i)) l (𝓝 1) := by
  have hu := h.rounded_limit hb
  rw [max_eq_left hβ] at hu
  refine ⟨h.lower_limit.squeeze' hu ?_ ?_,hu⟩
  · filter_upwards [h.interval schedule,h.size_pos] with i hi hp
    exact div_le_div_of_nonneg_right hi.2.2.1 hp.le
  filter_upwards [h.interval schedule,h.size_pos] with i hi hp
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hi.2.2.2) hp.le

/-- Positive limiting load. The precision and run length can grow
at any joint rate satisfying the active reliability condition. -/
theorem HighRate.optimal (h : HighRate l A P) (schedule : ∀ i, I i → D i)
    (he : ∀ᶠ i in l, 0 < E i ∧ E i < 1 / 2 ∧ 2 * E i < Fintype.card (I i) * P i)
    (hc : 0 < c) (hr : Tendsto (fun i => load (A i) (P i)) l (𝓝 c)) :
    Tendsto (fun i => (minimumBlock (A i) (schedule i) (P i) (E i) : ℝ) /
      leadingSize (A i) (Fintype.card (I i)) (P i) (E i)) l (𝓝 1) ∧
    Tendsto (fun i => (roundedSize (A i) (Fintype.card (I i)) (P i) (E i) : ℝ) /
      leadingSize (A i) (Fintype.card (I i)) (P i) (E i)) l (𝓝 1) := by
  have ht : Tendsto (fun i => penalty (load (A i) (P i))) l (𝓝 (penalty c)) :=
    (((hr.log hc.ne').neg).sub_const 1).add hr
  exact (h.long_run he hc hr).optimal schedule (ht.div_atTop h.noise_log) (by norm_num)

/-- At fixed limiting load `0<c<1` the inverse of `-log c - 1 + c`
is the precise coefficient. -/
theorem fixed_load (schedule : ∀ i, I i → D i) (ha : Tendsto A l atTop)
    (he : ∀ᶠ i in l, 0 < E i ∧ E i < 1 / 2 ∧ 2 * E i < Fintype.card (I i) * P i)
    (hc : 0 < c) (hc' : c < 1) (hr : Tendsto (fun i => load (A i) (P i)) l (𝓝 c)) :
    Tendsto (fun i => (minimumBlock (A i) (schedule i) (P i) (E i) : ℝ) /
      (unitSites (A i) * demand (Fintype.card (I i)) (E i))) l (𝓝 (penalty c)⁻¹) := by
  have h := highRate_of_load ha hc hc' hr
  have ht : Tendsto (fun i => penalty (load (A i) (P i))) l (𝓝 (penalty c)) :=
    (((hr.log hc.ne').neg).sub_const 1).add hr
  have hh := (h.optimal schedule he hc hr).1.mul (ht.inv₀ (penalty_pos hc hc').ne')
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [h.load_range] with i hi
  have := penalty_pos hi.1 hi.2
  unfold leadingSize
  field_simp

/-- **Critical cost.** The smallest feasible block scales as twice
the nominal step size times logarithmic demand, divided by the square
of the remaining load margin. -/
theorem HighRate.critical (h : HighRate l A P) (schedule : ∀ i, I i → D i)
    (he : ∀ᶠ i in l, 0 < E i ∧ E i < 1 / 2 ∧ 2 * E i < Fintype.card (I i) * P i)
    (hr : Tendsto (fun i => load (A i) (P i)) l (𝓝 1)) :
    Tendsto (fun i => (minimumBlock (A i) (schedule i) (P i) (E i) : ℝ) *
      (1 - load (A i) (P i))^2 / (unitSites (A i) * demand (Fintype.card (I i)) (E i)))
      l (𝓝 2) := by
  have hl := penalty_at_one (tendsto_nhdsWithin_iff.mpr
    ⟨hr,h.load_range.mono fun _ hi => hi.2⟩)
  have hh := (h.optimal schedule he zero_lt_one hr).1.div hl (by norm_num)
  rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num] at hh
  refine hh.congr' ?_
  filter_upwards [h.load_range] with i hi
  have := penalty_pos hi.1 hi.2
  simp only [Pi.div_apply,leadingSize]
  field_simp

end StabCode.Memory
