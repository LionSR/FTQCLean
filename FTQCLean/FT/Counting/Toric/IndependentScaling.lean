/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Toric.IndependentConverse

/-!
# Sharp order of the independent readout tradeoff

Take time blocks of length `⌊1 / p⌋`. At least `⌊T p⌋` disjoint blocks
fit. The erasure comparison and site count give an exponentially small
advantage over guessing at data rates above a fixed multiple of the
squared readout bias. Combined with the voting decoder this yields
matching orders in both the duration and the readout bias.
-/

open Finset Filter Topology Toric.Percolation

namespace Toric.Spacetime.Erased

variable {L T M : ℕ} {p q r ε : ℝ}

/-- The floor is important: this choice avoids an extra term `4 δ²` in
the readout charge while still paying a data cost of at most `exp (-4)`. -/
noncomputable def width (p : ℝ) := ⌊1 / p⌋₊

theorem width_mul_le_one (hp : 0 < p) : width p * p ≤ 1 :=
  (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))

private theorem exp_data (hp : 0 < p) (hp' : p ≤ 1 / 2) :
    1 - 2 * p ≤ Real.exp (-(2 * p / (1 - p))) := by
  rcases hp'.eq_or_lt with e | h
  · rw [e]
    exact (show (1 : ℝ) - 2 * (1 / 2) ≤ 0 by norm_num).trans (Real.exp_pos _).le
  have h1 : 0 < 1 - p := by linarith
  have h2 : 0 < 1 - 2 * p := by linarith
  have ha : 2 * p / (1 - p) < 2 := (div_lt_iff₀ h1).mpr (by linarith)
  have h3 : 0 < 2 - 2 * p / (1 - p) := sub_pos.mpr ha
  have hx := Real.exp_le_two_add_div_two_sub (by positivity) ha
  rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos _), mul_comm, ← le_div_iff₀ h2]
  refine hx.trans_eq ((div_eq_div_iff h3.ne' h2.ne').mpr ?_)
  field_simp
  ring

theorem data_bound (hp : 0 < p) (hp' : p ≤ 1 / 2) :
    (1 - 2 * p) ^ (2 * width p) ≤ 1 / 54 := by
  have h := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (1 / p))
  have hf : 1 ≤ width p * (p / (1 - p)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by linarith : 0 < 1 - p)]
    unfold width
    linarith
  refine (pow_le_pow_left₀ (by linarith) (exp_data hp hp') (2 * width p)).trans ?_
  rw [← Real.exp_natCast_mul]
  refine le_trans (Real.exp_le_exp.mpr (show _ ≤ -(4 : ℝ) by
    push_cast
    rw [mul_div_assoc]
    linarith)) ?_
  rw [Real.exp_neg, inv_eq_one_div]
  refine one_div_le_one_div_of_le (by norm_num) ?_
  calc
    (54 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 4 := by norm_num
    _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
    _ = Real.exp 4 := by rw [← Real.exp_natCast_mul]; norm_num

/-- Use any number of disjoint comparison blocks up to `⌊T p⌋`.
The tunable site rate is `r ≥ 1/27 + 4 (1/2 - q)^2 / p`. -/
theorem windows_of_rate (hL : 2 ≤ L) (hT : 1 ≤ T) (hp : 0 < p) (hp' : p ≤ 1 / 2)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hm : M ≤ T * p)
    (hr : p / 27 + 4 * (1 / 2 - q) ^ 2 ≤ r * p) :
    Windows L T (width p) M p q (Sites.bound L r) := by
  have hw := width_mul_le_one hp
  have full : M * width p ≤ T := by
    suffices (M : ℝ) * width p ≤ T by exact_mod_cast this
    calc
      _ ≤ (T * p) * width p := by gcongr
      _ = T * (width p * p) := by ring
      _ ≤ T := mul_le_of_le_one_right (by positivity) hw
  refine Windows.of_sites hL hT hp.le (by linarith) hq hq' full (data_bound hp hp') le_rfl ?_
  apply le_of_mul_le_mul_right _ hp
  linarith [mul_le_mul_of_nonneg_right hw (sq_nonneg (1 / 2 - q))]

/-- At `64 δ²` the geometric ratio can be taken to be `1/2`. -/
theorem windows_half (hL : 2 ≤ L) (hT : 1 ≤ T) (hp : 0 < p) (hp' : p ≤ 1 / 2)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hm : M ≤ T * p) (hr : 64 * (1 / 2 - q) ^ 2 ≤ p) :
    Windows L T (width p) M p q (Sites.bound L (1 / 10)) :=
  windows_of_rate hL hT hp hp' hq hq' hm (by linarith)

/-- **All decoders, independent data and measurement noise.** At least
`⌊T p⌋` blocks are available. A decoder may depend arbitrarily on the
rates, the number of rounds and the lattice side. -/
theorem failure_ge_half (hL : 2 ≤ L) (hT : 1 ≤ T) (hp : 0 < p) (hp' : p ≤ 1 / 2)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : 64 * (1 / 2 - q) ^ 2 ≤ p) (d : Vote.Recovery L T) :
    3 / 4 * (1 - Real.sqrt (Sites.bound L (1 / 10) ^ ⌊T * p⌋₊)) ≤
      Vote.failure hL d (faultWeight (phenomRate p q)) :=
  (windows_half hL hT hp hp' hq hq' (Nat.floor_le (by positivity)) hr).failure_ge hL d

/-- The site bound vanishes for every fixed rate below `1/5`. -/
theorem tendsto_site_bound (hr : 0 ≤ r) (hr' : r < 1 / 5) :
    Tendsto (fun L => Sites.bound L r) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one 1 (r := 5 * r) (by positivity)
    (by linarith)
  have ht : Tendsto (fun L : ℕ => L / 2 - 1) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop (2 * n + 2)] with m hm
    omega
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 5 * r)
    (by linarith)
  have hh := ((h.const_mul 2).add (hpow.const_mul 3)).mul_const (8 * r ^ 2)
  simp only [pow_one, mul_zero, zero_add, zero_mul] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hh.comp ht)
    (fun _ => Sites.bound_nonneg _ hr) fun L => ?_
  have hl : (L : ℝ) ≤ 2 * (↑(L / 2 - 1) : ℝ) + 3 := by
    exact_mod_cast (show L ≤ 2 * (L / 2 - 1) + 3 by omega)
  calc
    _ = L * (8 * r ^ 2 * (5 * r) ^ (L / 2 - 1)) := by unfold Sites.bound; ring
    _ ≤ (2 * (↑(L / 2 - 1) : ℝ) + 3) * (8 * r ^ 2 * (5 * r) ^ (L / 2 - 1)) :=
      mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by simp only [Function.comp_apply]; ring

/-- A uniform obstruction at `25 δ²`, with a slower geometric ratio
`133 / 135`. The duration and both rates may all depend on `L`. -/
theorem eventually_failure_ge (he : ε < 3 / 4) :
    ∀ᶠ L : ℕ in atTop, ∀ (hL : 2 ≤ L) (T : ℕ) (_ : 1 ≤ T) (p q : ℝ),
      0 < p → p ≤ 1 / 2 → 0 ≤ q → q ≤ 1 →
      max ((1 : ℝ) / T) (25 * (1 / 2 - q) ^ 2) ≤ p → ∀ d : Vote.Recovery L T,
      ε < Vote.failure hL d (faultWeight (phenomRate p q)) := by
  have ht := (tendsto_site_bound (by norm_num : (0 : ℝ) ≤ 133 / 675) (by norm_num)).sqrt
  rw [Real.sqrt_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < 1 - 4 * ε / 3 by linarith))]
    with L hl
  intro hL T hT p q hp hp' hq hq' hr d
  rw [max_le_iff] at hr
  have hm : ((1 : ℕ) : ℝ) ≤ T * p := by
    have : (0 : ℝ) < T := by positivity
    simpa [mul_comm] using (div_le_iff₀ this).mp hr.1
  have h := (windows_of_rate hL hT hp hp' hq hq' hm
    (r := 133 / 675) (by linarith [hr.2])).failure_ge hL d
  rw [pow_one] at h
  exact lt_of_lt_of_le (by linarith) h

private theorem half_bound (h : 8 ≤ L) : Sites.bound L (1 / 10) ≤ 9 / 100 := by
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    by_cases hl : L ≤ 9
    · interval_cases L <;> norm_num [Sites.bound]
    obtain ⟨n,rfl⟩ : ∃ n, L = n + 2 := ⟨L - 2,by omega⟩
    refine le_trans ?_ (ih n (by omega) (by omega))
    have hn : (8 : ℝ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
    rw [Sites.bound,Sites.bound,show (n + 2) / 2 - 1 = n / 2 - 1 + 1 by omega,
      pow_succ (5 * (1 / 10 : ℝ))]
    push_cast
    have hx : 0 ≤ (5 * (1 / 10 : ℝ)) ^ (n / 2 - 1) := by positivity
    nlinarith

/-- **Explicit finite obstruction.** Side eight already suffices for
every decoder's failure probability to exceed one half. -/
theorem failure_ge_finite (hL : 8 ≤ L) (hT : 1 ≤ T) (hp : 0 < p) (hp' : p ≤ 1 / 2)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hr : max ((1 : ℝ) / T) (64 * (1 / 2 - q) ^ 2) ≤ p)
    (d : Vote.Recovery L T) :
    21 / 40 ≤ Vote.failure (by omega) d (faultWeight (phenomRate p q)) := by
  rw [max_le_iff] at hr
  have hm : ((1 : ℕ) : ℝ) ≤ T * p := by
    have : (0 : ℝ) < T := by positivity
    simpa [mul_comm] using (div_le_iff₀ this).mp hr.1
  have h := (windows_half (L := L) (by omega) hT hp hp' hq hq' hm hr.2).failure_ge (by omega) d
  rw [pow_one] at h
  have hs : Real.sqrt (Sites.bound L (1 / 10)) ≤ 3 / 10 :=
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num; exact half_bound hL⟩)
  linarith

/-- Supremum of correctable rates for the specific product law. The
decoder can be tailored to that law. -/
noncomputable def maxIndependentRate (hL : 2 ≤ L) (T : ℕ) (q ε : ℝ) : ℝ :=
  sSup {p : ℝ | 0 ≤ p ∧ p ≤ 1 / 2 ∧ ∃ d : Vote.Recovery L T,
    Vote.failure hL d (faultWeight (phenomRate p q)) ≤ ε}

private theorem maxIndependentRate_of_converse (hL : 2 ≤ L) (hT : 1 ≤ T) (hq : 0 ≤ q)
    (hq' : q ≤ 1 / 2) (fit : 2 * L * Vote.layers T q * (1 / 2 : ℝ) ^ ((L + 1) / 2) ≤ ε)
    {R : ℝ} (hR : 0 < R)
    (upper : ∀ p, 0 < p → p ≤ 1 / 2 → R ≤ p → ∀ d : Vote.Recovery L T,
      ε < Vote.failure hL d (faultWeight (phenomRate p q))) :
    Vote.safeRate T q ≤ maxIndependentRate hL T q ε ∧ maxIndependentRate hL T q ε ≤ R := by
  let S := {p : ℝ | 0 ≤ p ∧ p ≤ 1 / 2 ∧ ∃ d : Vote.Recovery L T,
    Vote.failure hL d (faultWeight (phenomRate p q)) ≤ ε}
  have ht : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hs₀ : 0 ≤ Vote.safeRate T q := le_max_of_le_left (by positivity)
  have hs : Vote.safeRate T q ≤ 1 / 2 := by
    refine max_le (one_div_le_one_div_of_le (by norm_num) (by linarith)) ?_
    nlinarith
  have mem : Vote.safeRate T q ∈ S := by
    refine ⟨hs₀,hs,Vote.recover (Vote.safeRate T q) q,?_⟩
    have h := isLocalStochastic_faultWeight (phenomRate_nonneg (L := L) (T := T) hs₀ hq)
      (phenomRate_le_one (by linarith) (by linarith))
    exact (Vote.failure_recover_le hL hT h hs₀ hq hq' le_rfl).trans fit
  have bound : ∀ p ∈ S, p ≤ R := by
    rintro p ⟨_,hp',d,hd⟩
    exact le_of_not_gt fun hr => (upper p (hR.trans hr) hp' hr.le d).not_ge hd
  exact ⟨le_csSup ⟨_,fun p => bound p⟩ mem, csSup_le ⟨_,mem⟩ bound⟩

/-- **Matching finite-size rate scaling for independent faults.**
With `δ = 1/2 - q`, the lower bound is `max (1/(72T)) (δ²/10000)`.
The upper bound holds even with full knowledge of the product law. -/
theorem maxIndependentRate_bounds (hL : 8 ≤ L) (hT : 1 ≤ T) (hq : 0 ≤ q)
    (hq' : q ≤ 1 / 2) (he : ε ≤ 1 / 2)
    (fit : 2 * L * Vote.layers T q * (1 / 2 : ℝ) ^ ((L + 1) / 2) ≤ ε) :
    Vote.safeRate T q ≤ maxIndependentRate (by omega : 2 ≤ L) T q ε ∧
      maxIndependentRate (by omega : 2 ≤ L) T q ε ≤ max ((1 : ℝ) / T) (64 * (1 / 2 - q) ^ 2) :=
  maxIndependentRate_of_converse (by omega) hT hq hq' fit (by positivity)
    (fun _ hp hp' hr d => lt_of_lt_of_le (by linarith)
      (failure_ge_finite hL hT hp hp' hq (by linarith) hr d))

end Toric.Spacetime.Erased
