/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.Exponent

/-!
# Exact error exponent at high rates

Write `R` for the limiting logical qubits per use. For `0 < p < 1/2` and
`p ≤ (1-R)/2 ≤ 4p/(1+3p)`, the best entanglement infidelity has exponent
`D((1-R)/2 ‖ p)`. For `p ≥ 1/5` this accounts for every rate from zero to
capacity, including zero when at least one logical qubit is transmitted.
The proof uses no algebraic restriction on codes in the converse.
-/

open Filter Real BernoulliShift
open scoped Topology

namespace Capacity.Erasure

variable {ι : Type*} {f : Filter ι} {N K : ι → ℕ} {p r R : ℝ}

/-- The tilt for the upper bound is two square-root counts beyond
the half-redundancy cutoff. -/
private noncomputable def above (p : ℝ) (n k : ℕ) :=
  max p (cutoff n k + 2 / √n)

private theorem outside (p : ℝ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (n : ℝ) < 2 * (n * above p n k - √n) + k := by
  have hs : 0 < √(n : ℝ) := by positivity
  have he : n * (2 / √(n : ℝ)) = 2 * √n := by
    field_simp
    rw [sq_sqrt (by positivity)]
  have hu := mul_le_mul_of_nonneg_left (le_max_right p (cutoff n k + 2 / √n))
    (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_add,he,cutoff_mul hn] at hu
  unfold above
  linarith only [hu,hs]

/-- **Exact exponent**, including the critical and capacity endpoints.
Lengths and rates may be taken along arbitrary filters. -/
theorem reliability (hp : 0 < p) (hpr : p ≤ r) (hr : r < 1) (hc : r ≤ critical p)
    (hn : Tendsto N f atTop) (hk : ∀ᶠ i in f, 1 ≤ K i ∧ K i ≤ N i)
    (hlim : Tendsto (fun i => cutoff (N i) (K i)) f (𝓝 r)) :
    Tendsto (fun i => exponent (N i) (K i) p) f (𝓝 (divergence p r)) := by
  let s (i : ι) := above p (N i) (K i)
  have hn' : Tendsto (fun i => (N i : ℝ)) f atTop := tendsto_natCast_atTop_atTop.comp hn
  have hs₀ := Real.tendsto_sqrt_atTop.comp hn'
  have hs : Tendsto s f (𝓝 r) := by
    have hu := (tendsto_const_nhds (x := p)).max (hlim.add (hs₀.const_div_atTop 2))
    rwa [add_zero,max_eq_right hpr] at hu
  have h₁ := (hs.log (hp.trans_le hpr).ne').sub_const (log p)
  have h₂ := ((hs.const_sub 1).log (sub_pos.mpr hr).ne').sub_const (log (1-p))
  have hd : Tendsto (fun i => divergence p (s i)) f (𝓝 (divergence p r)) :=
    (hs.mul h₁).add ((hs.const_sub 1).mul h₂)
  have hl : Tendsto (fun i => BernoulliShift.slope p (s i)) f
      (𝓝 (BernoulliShift.slope p r)) := h₁.sub h₂
  have hu := (hd.add (hl.div_atTop hs₀)).add (hn'.const_div_atTop (log 8))
  rw [add_zero,add_zero] at hu
  have hb := ((hlim.sub_const r).mul_const (BernoulliShift.slope p r)).const_add
    (divergence p r)
  rw [sub_self,zero_mul,add_zero] at hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hb hu ?_ ?_
  · filter_upwards [hk] with i hi
    exact exponent_lower hi.1 hi.2 hp hpr hr hc
  filter_upwards [hk,hs.eventually (gt_mem_nhds hr)] with i hi hj
  exact exponent_upper hi.1 hi.2 hp (le_max_left _ _) hj (outside p (hi.1.trans hi.2) _)

/-- A direct coding-rate formulation in qubits per channel use. -/
theorem reliability_rate (hp : 0 < p) (hR : 0 ≤ R) (hcap : R ≤ 1 - 2 * p)
    (hc : 1 - 2 * critical p ≤ R) (hn : Tendsto N f atTop)
    (hk : ∀ᶠ i in f, 1 ≤ K i ∧ K i ≤ N i)
    (hlim : Tendsto (fun i => (K i : ℝ) / N i) f (𝓝 R)) :
    Tendsto (fun i => exponent (N i) (K i) p) f (𝓝 (divergence p ((1-R)/2))) :=
  reliability hp (by linarith) (by linarith) (by linarith) hn hk
    ((hlim.const_sub 1).div_const 2)

/-- At and above twenty percent erasure, the entire range of nonnegative
rates through capacity is covered by the exponent formula. -/
theorem reliability_full (hp : 1 / 5 ≤ p) (hR : 0 ≤ R) (hcap : R ≤ 1 - 2 * p)
    (hn : Tendsto N f atTop) (hk : ∀ᶠ i in f, 1 ≤ K i ∧ K i ≤ N i)
    (hlim : Tendsto (fun i => (K i : ℝ) / N i) f (𝓝 R)) :
    Tendsto (fun i => exponent (N i) (K i) p) f (𝓝 (divergence p ((1-R)/2))) := by
  have hp' : 0 < p := by linarith
  have hc : 1 / 2 ≤ critical p := by
    rw [critical,le_div_iff₀ (by positivity)]
    linarith
  exact reliability_rate hp' hR hcap (by linarith) hn hk hlim

end Capacity.Erasure
