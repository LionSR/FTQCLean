/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.Block

/-!
# Asymptotically optimal physical block sizes

The target is to store `k` logical qubits with infidelity at most `2⁻ˡ`.
Even the excess of the closed prescription over `k / (1-2p)` is asymptotic
to the optimal excess. The comparison works along varying rates, including
rates arbitrarily close to the half-erasure threshold.
-/

open Filter Real
open scoped Topology

namespace Capacity.Erasure

noncomputable section

variable {ι : Type*} {f : Filter ι} {N M K L : ι → ℕ} {P : ι → ℝ}

/-- Excess physical width in whole-block units, before normalization. -/
def excess (n k : ℕ) (p : ℝ) : ℝ := n - (k : ℝ) / (1 - 2*p)

/-- Difference from the capacity line, measured in units of `scale`. -/
def gap (n k l : ℕ) (p : ℝ) : ℝ :=
  ((n : ℝ) - k - 2 * n * p) / scale n l p

theorem Moderate.increase (h : Moderate f M L P) (hle : ∀ᶠ i in f, M i ≤ N i) :
    Moderate f N L P := by
  refine ⟨?_,h.growth,?_⟩
  · filter_upwards [h.valid,hle] with i hi hn
    exact ⟨hi.1.trans_le hn,hi.2⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.small ?_ ?_
  · filter_upwards [h.valid] with i hi
    have hp := hi.2.1
    have hp' := sub_pos.mpr hi.2.2
    unfold countVariance
    positivity
  filter_upwards [h.valid,hle] with i hi hn
  have hp := hi.2.1
  have hp' := sub_pos.mpr hi.2.2
  have hm := hi.1
  unfold countVariance
  gcongr

theorem Moderate.physical (h : Moderate f N L P)
    (hp : ∀ᶠ i in f, P i < 1 / 2) (hk : ∀ᶠ i in f, 1 ≤ K i)
    (hf : ∀ᶠ i in f, K i ∈ feasible (N i) (P i) (1 / 2 ^ L i))
    (hu : ∀ᶠ i in f, N i ≤ provision (K i) (L i) (P i)) :
    Tendsto (fun i => gap (N i) (K i) (L i) (P i)) f (𝓝 (2 * √(2 * log 2))) := by
  have hh := h.growth.eventually (eventually_ge_atTop 4)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h.necessary_limit h.margin_limit ?_ ?_
  · filter_upwards [h.valid,hp,hk,hh,hf,hu] with i hi hq ht hl hv hb
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (sandwich hi.2.1 hq ht hl hv hb).1 _) (sqrt_nonneg _)
  filter_upwards [h.valid,hp,hk,hh,hf,hu] with i hi hq ht hl hv hb
  exact div_le_div_of_nonneg_right
    (sub_le_sub_right (sandwich hi.2.1 hq ht hl hv hb).2.le _) (sqrt_nonneg _)

/-- It suffices to check the growth assumption at the optimum. -/
theorem width_limits
    (h : Moderate f (fun i => minimum (K i) (L i) (P i)) L P)
    (hp : ∀ᶠ i in f, P i < 1 / 2) (hk : ∀ᶠ i in f, 1 ≤ K i) :
    Tendsto (fun i => gap (minimum (K i) (L i) (P i)) (K i) (L i) (P i))
      f (𝓝 (2 * √(2 * log 2))) ∧
    Tendsto (fun i => gap (provision (K i) (L i) (P i)) (K i) (L i) (P i))
      f (𝓝 (2 * √(2 * log 2))) := by
  have hle : ∀ᶠ i in f, minimum (K i) (L i) (P i) ≤ provision (K i) (L i) (P i) := by
    filter_upwards [h.valid,hp] with i hi hq
    exact minimum_le_provision _ _ hi.2.1 hq
  constructor
  · refine h.physical hp hk ?_ hle
    filter_upwards [h.valid,hp] with i hi hq
    exact minimum_valid _ _ hi.2.1 hq
  refine (h.increase (N := fun i => provision (K i) (L i) (P i)) hle).physical hp hk ?_
    (Eventually.of_forall fun _ => le_rfl)
  filter_upwards [h.valid,hp] with i hi hq
  exact provision_valid hi.2.1 hq le_rfl

private theorem positive_excess {n k l : ℕ} {p : ℝ} (hp : p < 1 / 2)
    (hg : 0 < gap n k l p) : 0 < excess n k p := by
  have h : 0 < (n : ℝ) - k - 2 * n * p := by
    by_contra! h
    exact hg.not_ge (div_nonpos_of_nonpos_of_nonneg h (sqrt_nonneg _))
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < 1 - 2*p)).mpr (by linarith))

private theorem relative {m n k l : ℕ} {p : ℝ} (hmn : m ≤ n) (hp : 0 < p) (hp' : p < 1 / 2)
    (hm : 0 < gap m k l p) (hn : 0 < gap n k l p) :
    (gap m k l p / gap n k l p)^2 ≤ excess m k p / excess n k p ∧
      excess m k p / excess n k p ≤ 1 := by
  have ha := positive_excess hp' hm
  have hb := positive_excess hp' hn
  have hq : 0 < 1 - 2*p := by linarith
  have hs : (0 : ℝ) < scale m l p := lt_of_le_of_ne (sqrt_nonneg _) (by
    intro he
    rw [gap,← he,div_zero] at hm
    exact hm.false)
  have ht : (0 : ℝ) < scale n l p := lt_of_le_of_ne (sqrt_nonneg _) (by
    intro he
    rw [gap,← he,div_zero] at hn
    exact hn.false)
  have he (w : ℕ) : gap w k l p = (1 - 2*p) * excess w k p / scale w l p := by
    rw [gap,excess,mul_sub,mul_div_cancel₀ _ hq.ne']
    ring
  have h' : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
  constructor
  · rw [he,he]
    field_simp
    have hc : 0 < 1 - p := by linarith
    rw [scale,scale,sq_sqrt (by unfold countVariance; positivity),
      sq_sqrt (by unfold countVariance; positivity)]
    have ht : excess m k p * n ≤ excess n k p * m := by
      unfold excess
      linarith only [mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ (k : ℝ) / (1 - 2*p))]
    unfold countVariance
    linarith only [mul_le_mul_of_nonneg_right ht (show 0 ≤ p * (1-p) * l by positivity)]
  exact (div_le_one hb).mpr (sub_le_sub_right h' _)

/-- **Asymptotic optimality down to the excess over capacity.** This
version only uses moderate deviations at the optimal physical width. -/
theorem minimum_excess_ratio
    (h : Moderate f (fun i => minimum (K i) (L i) (P i)) L P)
    (hp : ∀ᶠ i in f, P i < 1 / 2) (hk : ∀ᶠ i in f, 1 ≤ K i) :
    Tendsto (fun i => excess (minimum (K i) (L i) (P i)) (K i) (P i) /
      excess (provision (K i) (L i) (P i)) (K i) (P i)) f (𝓝 1) := by
  have h₂ := log_pos (by norm_num : (1 : ℝ) < 2)
  have hx : 0 < 2 * √(2 * log 2) := by positivity
  obtain ⟨hm,hn⟩ := width_limits h hp hk
  have ht := (hm.div hn hx.ne').pow 2
  rw [div_self hx.ne',one_pow] at ht
  have hh := hm.eventually (lt_mem_nhds hx)
  have hu := hn.eventually (lt_mem_nhds hx)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [h.valid,hp,hh,hu] with i hi hq hv hw
    exact (relative (minimum_le_provision _ _ hi.2.1 hq) hi.2.1 hq hv hw).1
  filter_upwards [h.valid,hp,hh,hu] with i hi hq hv hw
  exact (relative (minimum_le_provision _ _ hi.2.1 hq) hi.2.1 hq hv hw).2

theorem Moderate.minimum (h : Moderate f K L P) (hp : ∀ᶠ i in f, P i < 1 / 2) :
    Moderate f (fun i => Erasure.minimum (K i) (L i) (P i)) L P := by
  refine h.increase ?_
  filter_upwards [h.valid,hp,h.growth.eventually (eventually_ge_atTop 2)] with i hi hq hl
  exact logical_le_minimum _ hl hi.2.1 hq

/-- The input-only sufficient conditions allow any positive payload
sequence, any `0 < p < 1/2`, and `l → ∞` with `l=o(k p(1-p))`. -/
theorem Moderate.optimal_width (h : Moderate f K L P) (hp : ∀ᶠ i in f, P i < 1 / 2) :
    Tendsto (fun i => excess (Erasure.minimum (K i) (L i) (P i)) (K i) (P i) /
      excess (provision (K i) (L i) (P i)) (K i) (P i)) f (𝓝 1) :=
  minimum_excess_ratio (h.minimum hp) hp (h.valid.mono fun _ hi => hi.1)

end

end Capacity.Erasure
