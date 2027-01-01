/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.BlockSize.Penalty

/-!
# The common scale in the necessary and sufficient memory bounds

Take the check fraction to be at most `1/a`. Both the expensive and
the cheap step counts differ from the nominal number of checks per
step by bounded constants. We track the resulting relative entropy
loss uniformly when the required rate and the physical noise both vary.
-/

open Filter Topology Real

namespace StabCode.Memory

/-- Nominal checks per step including the iterated logarithm. -/
def unitChecks (a : ℕ) := price (Nat.log 2 a)

/-- Nominal physical sites per step. -/
def unitSites (a : ℕ) := a * unitChecks a

/-- Occupancy, the expected fault count in one step at the
corresponding independent rate. -/
noncomputable def load (a : ℕ) (p : ℝ) := unitSites a * p

/-- A step between the converse and the construction. -/
def InBand (a g : ℕ) :=
  lowerStep a (Nat.log 2 a) ≤ g ∧ g ≤ upperStep a (Nat.log 2 a)

variable {a g : ℕ}

theorem unitChecks_range (ha : 16 ≤ a) : 4 ≤ unitChecks a ∧ unitChecks a ≤ a := by
  let w := Nat.log 2 a
  have hw : 4 ≤ w := Nat.le_log_of_pow_le (by decide) ha
  have h₀ : Nat.clog 2 w ≤ w := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have h₁ : 2 * w ≤ 2 ^ w := by
    clear h₀
    clear_value w
    induction w,hw using Nat.le_induction with
    | base => decide
    | succ w _ ih => rw [pow_succ]; omega
  have h₂ : 2 ^ w ≤ a := Nat.pow_log_le_self _ (by omega)
  change 4 ≤ w + Nat.clog 2 w ∧ w + Nat.clog 2 w ≤ a
  omega

theorem band_bounds (ha : 16 ≤ a) :
    a ≤ lowerStep a (Nat.log 2 a) ∧
    lowerStep a (Nat.log 2 a) ≤ a * lowerBudget (Nat.log 2 a) ∧
    a * lowerBudget (Nat.log 2 a) ≤ unitSites a ∧
    unitSites a ≤ upperStep a (Nat.log 2 a) := by
  have hw : 4 ≤ Nat.log 2 a := Nat.le_log_of_pow_le (by decide) ha
  obtain ⟨hl,hu,_⟩ := lowerBudget_bounds hw
  unfold unitSites unitChecks lowerStep upperStep upperBudget
  refine ⟨?_,Nat.mul_le_mul_right _ (by omega),Nat.mul_le_mul_left _ hu,
    Nat.mul_le_mul_left _ (by omega)⟩
  exact le_trans (by omega : a ≤ (a - 1) * 4) (Nat.mul_le_mul_left _ (hw.trans hl))

theorem InBand.deviation (h : InBand a g) (ha : 16 ≤ a) :
    |(g : ℝ) / unitSites a - 1| ≤ 9 / unitChecks a := by
  have hw : 4 ≤ Nat.log 2 a := Nat.le_log_of_pow_le (by decide) ha
  obtain ⟨_,hl,hu⟩ := lowerBudget_bounds hw
  have hb := unitChecks_range ha
  have hl' : lowerBudget (Nat.log 2 a) ≤ a := hl.trans hb.2
  have h₁ : unitSites a ≤ g + 9 * a := by
    have hg := h.1
    rw [lowerStep,Nat.sub_mul,one_mul] at hg
    have hh := Nat.mul_le_mul_left a hu
    rw [mul_add] at hh
    unfold unitSites unitChecks
    omega
  have h₂ : g ≤ unitSites a + 9 * a := by
    simpa only [upperStep,upperBudget,unitSites,unitChecks,mul_add,mul_comm a 9] using h.2
  have h₃ : (unitSites a : ℝ) ≤ g + 9 * (a : ℝ) := by exact_mod_cast h₁
  have h₄ : (g : ℝ) ≤ unitSites a + 9 * (a : ℝ) := by exact_mod_cast h₂
  have h₅ : 0 < (unitSites a : ℝ) := by unfold unitSites; have := hb.1; positivity
  rw [div_sub_one h₅.ne',abs_div,abs_of_pos h₅,div_le_iff₀ h₅,
    show 9 / (unitChecks a : ℝ) * unitSites a = 9 * a by
      rw [unitSites,Nat.cast_mul,mul_left_comm,div_mul_cancel₀ _ (by have := hb.1; positivity),
        mul_comm]]
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

variable {α : Type*} {l : Filter α} {A G : α → ℕ} {P : α → ℝ}

theorem bit_growth (ha : Tendsto A l atTop) :
    Tendsto (fun i => Nat.log 2 (A i)) l atTop :=
  tendsto_atTop.2 fun b => (ha.eventually (eventually_ge_atTop (2 ^ b))).mono
    fun _ hi => Nat.le_log_of_pow_le (by decide) hi

theorem unitChecks_tendsto (ha : Tendsto A l atTop) :
    Tendsto (fun i => (unitChecks (A i) : ℝ)) l atTop :=
  tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun _ => Nat.le_add_right _ _)
    (bit_growth ha))

/-- The check density tends to zero and the load stays below one
by more than the uncertainty in the step constants. -/
structure HighRate (l : Filter α) (A : α → ℕ) (P : α → ℝ) : Prop where
  growth : Tendsto A l atTop
  positive : ∀ᶠ i in l, 0 < P i
  room : Tendsto (fun i => unitChecks (A i) * (1 - load (A i) (P i))) l atTop

namespace HighRate

variable (h : HighRate l A P)

include h

theorem checks : Tendsto (fun i => (unitChecks (A i) : ℝ)) l atTop :=
  unitChecks_tendsto h.growth

theorem step_growth (hg : ∀ᶠ i in l, InBand (A i) (G i)) : Tendsto G l atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [hg,h.growth.eventually (eventually_ge_atTop 16),
    h.growth.eventually (eventually_ge_atTop b)] with i hi ha hb
  exact hb.trans ((band_bounds ha).1.trans hi.1)

theorem sites : Tendsto (fun i => unitSites (A i)) l atTop := by
  apply h.step_growth
  filter_upwards [h.growth.eventually (eventually_ge_atTop 16)] with i hi
  obtain ⟨_,h₁,h₂,h₃⟩ := band_bounds hi
  exact ⟨h₁.trans h₂,h₃⟩

theorem load_range : ∀ᶠ i in l, 0 < load (A i) (P i) ∧ load (A i) (P i) < 1 := by
  filter_upwards [h.positive,h.sites.eventually (eventually_gt_atTop 0),
    h.room.eventually (eventually_gt_atTop 0)] with i hp hg hr
  exact ⟨mul_pos (by positivity) hp,sub_pos.mp (pos_of_mul_pos_right hr (Nat.cast_nonneg _))⟩

theorem noise : Tendsto P l (𝓝[>] 0) := by
  have hl : Tendsto (fun i => (unitSites (A i) : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp h.sites
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.squeeze' (hl.const_div_atTop 1)
    (h.positive.mono fun _ hi => hi.le) ?_,h.positive⟩
  filter_upwards [h.load_range,h.sites.eventually (eventually_gt_atTop 0)] with i hu hg
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact hu.2.le

theorem step_ratio (hg : ∀ᶠ i in l, InBand (A i) (G i)) :
    Tendsto (fun i => (G i : ℝ) / unitSites (A i)) l (𝓝 1) := by
  have ht := h.checks.const_div_atTop 9
  have hh := (hg.and (h.growth.eventually (eventually_ge_atTop 16))).mono
    fun i hi => abs_le.mp (hi.1.deviation hi.2)
  refine Tendsto.squeeze' (by simpa using ht.const_sub 1) (by simpa using ht.const_add 1)
    (hh.mono fun _ hi => by linarith [hi.1]) (hh.mono fun _ hi => by linarith [hi.2])

theorem step_change (hg : ∀ᶠ i in l, InBand (A i) (G i)) :
    Tendsto (fun i => ((G i : ℝ) / unitSites (A i) - 1) / (1 - load (A i) (P i))) l (𝓝 0) := by
  let f (i : α) := ((G i : ℝ) / unitSites (A i) - 1) / (1 - load (A i) (P i))
  have ht := h.room.const_div_atTop 9
  have hh : ∀ᶠ i in l, |f i| ≤ 9 / (unitChecks (A i) * (1 - load (A i) (P i))) := by
    filter_upwards [hg,h.growth.eventually (eventually_ge_atTop 16),h.load_range]
      with i hi ha hu
    unfold f
    rw [abs_div,abs_of_pos (sub_pos.mpr hu.2),← div_div]
    exact div_le_div_of_nonneg_right (hi.deviation ha) (sub_nonneg.mpr hu.2.le)
  exact Tendsto.squeeze' (by simpa using ht.neg) ht
    (hh.mono fun _ hi => (abs_le.mp hi).1) (hh.mono fun _ hi => (abs_le.mp hi).2)

omit h in
private theorem load_change {i : α} (hn : 0 < unitSites (A i)) (g : ℕ) :
    (g : ℝ) * P i = load (A i) (P i) * (g / (unitSites (A i) : ℝ)) := by
  unfold load
  field_simp

theorem below (hg : ∀ᶠ i in l, InBand (A i) (G i)) :
    ∀ᶠ i in l, 0 < (G i : ℝ) * P i ∧ (G i : ℝ) * P i < 1 := by
  filter_upwards [h.positive,h.load_range,h.sites.eventually (eventually_gt_atTop 0),
    (h.step_growth hg).eventually (eventually_gt_atTop 0),
    (h.step_change hg).eventually_lt_const zero_lt_one] with i hp hu hn hv hd
  refine ⟨by positivity,?_⟩
  rw [div_lt_iff₀ (sub_pos.mpr hu.2)] at hd
  rw [load_change hn]
  nlinarith only [mul_lt_mul_of_pos_left hd hu.1,sq_nonneg (1 - load (A i) (P i))]

theorem margin_ratio (hg : ∀ᶠ i in l, InBand (A i) (G i)) :
    Tendsto (fun i => margin (G i) (P i) / penalty (load (A i) (P i))) l (𝓝 1) := by
  have h₁ := penalty_stable h.load_range (h.step_ratio hg) (h.step_change hg)
  have h₂ := margin_stable (h.step_growth hg) (h.positive.and
    ((h.below hg).mono fun _ hi => hi.2))
  have hh := h₂.mul h₁
  rw [one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [h.below hg,h.sites.eventually (eventually_gt_atTop 0)] with i hi hn
  simp only [← load_change hn]
  exact div_mul_div_cancel₀ (penalty_pos hi.1 hi.2).ne'

theorem lower : ∀ᶠ i in l, InBand (A i) (lowerStep (A i) (Nat.log 2 (A i))) := by
  filter_upwards [h.growth.eventually (eventually_ge_atTop 16)] with i ha
  obtain ⟨_,h₁,h₂,h₃⟩ := band_bounds ha
  exact ⟨le_rfl,h₁.trans (h₂.trans h₃)⟩

theorem upper : ∀ᶠ i in l, InBand (A i) (upperStep (A i) (Nat.log 2 (A i))) := by
  filter_upwards [h.lower] with i hi using ⟨hi.2,le_rfl⟩

theorem lower_size : ∀ᶠ i in l, InBand (A i) (A i * lowerBudget (Nat.log 2 (A i))) := by
  filter_upwards [h.growth.eventually (eventually_ge_atTop 16)] with i ha
  obtain ⟨_,h₁,h₂,h₃⟩ := band_bounds ha
  exact ⟨h₁,h₂.trans h₃⟩

theorem step_noise (hg : ∀ᶠ i in l, InBand (A i) (G i)) :
    ∀ᶠ i in l, 1 < G i ∧ 0 < P i ∧ P i < (G i : ℝ)⁻¹ := by
  filter_upwards [h.positive,h.below hg,
    (h.step_growth hg).eventually (eventually_gt_atTop 1)] with i hp hu hh
  refine ⟨hh,hp,?_⟩
  rw [← one_div,lt_div_iff₀ (by positivity),mul_comm]
  exact hu.2

theorem noise_log : Tendsto (fun i => log ((P i)⁻¹)) l atTop :=
  tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h.noise)

theorem gain_ratio {β : ℝ} (hg : ∀ᶠ i in l, InBand (A i) (G i))
    (hb : Tendsto (fun i => penalty (load (A i) (P i)) / log ((P i)⁻¹)) l (𝓝 β)) :
    Tendsto (fun i => penalty (load (A i) (P i)) / gain (G i) (P i)) l (𝓝 (max 1 (2 * β))) := by
  have h₁ : Tendsto (fun i => penalty (load (A i) (P i)) / margin (G i) (P i)) l (𝓝 1) := by
    simpa only [inv_div,inv_one] using (h.margin_ratio hg).inv₀ one_ne_zero
  have h₂ : Tendsto (fun i => penalty (load (A i) (P i)) / -log (√(P i) / 3))
      l (𝓝 (2 * β)) := by
    have ha := (h.noise_log.const_div_atTop (log 3)).const_add (1/2)
    have hh := hb.div ha (by norm_num)
    rw [add_zero,show β / (1 / 2) = 2 * β by ring] at hh
    refine hh.congr' ?_
    filter_upwards [h.positive,h.noise_log.eventually (eventually_gt_atTop 0)] with i hp hn
    simp only [Pi.div_apply,log_div (sqrt_pos.mpr hp).ne' (by norm_num : (3 : ℝ) ≠ 0),
      log_sqrt hp.le]
    rw [log_inv] at hn ⊢
    rw [div_div,mul_comm (-log (P i)),show ((1 : ℝ) / 2 + log 3 / -log (P i)) * -log (P i) =
      -(log (P i) / 2 - log 3) by rw [add_mul,div_mul_cancel₀ _ hn.ne']; ring]
  refine (h₁.max h₂).congr' ?_
  filter_upwards [h.step_noise hg,h.load_range] with i hi hu
  have hpos := gain_pos hi.1 hi.2.1 hi.2.2
  have hc := (penalty_pos hu.1 hu.2).le
  rw [gain] at hpos ⊢
  rcases le_total (margin (G i) (P i)) (-log (√(P i) / 3)) with hle|hle
  · rw [min_eq_left hle,max_eq_left (div_le_div_of_nonneg_left hc
      (lt_min_iff.mp hpos).1 hle)]
  rw [min_eq_right hle,max_eq_right (div_le_div_of_nonneg_left hc
    (lt_min_iff.mp hpos).2 hle)]

end HighRate

end StabCode.Memory
