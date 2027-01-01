/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.Width

/-!
# Moderate deviations at the half-erasure threshold

When the erasure probability approaches one half and the requested
log precision diverges, a single logical qubit already forces the
block to be very long compared to log precision. In this regime no
relative growth hypothesis on the payload is necessary.
-/

open Finset Filter Real
open scoped Topology

namespace Capacity.Erasure

noncomputable section

variable {n k l : ℕ} {p : ℝ}

/-- Under fair erasure flags, at least half of the probability exceeds
the half-redundancy cutoff for any nonempty logical register. -/
theorem fair_tail (n : ℕ) (hk : 1 ≤ k) :
    1 / 2 ≤ ∑ S : Finset (Fin n) with n < 2 * S.card + k, erasureWeight (1 / 2) S := by
  let e : Finset (Fin n) ≃ Finset (Fin n) :=
    ⟨fun S => Sᶜ,fun S => Sᶜ,compl_compl,compl_compl⟩
  let g (S : Finset (Fin n)) := if n < 2 * S.card + k then erasureWeight (1 / 2) S else 0
  have h : 1 ≤ ∑ S, (g S + g (e S)) := by
    conv_lhs => rw [← sum_erasureWeight (ι := Fin n) (1 / 2)]
    apply sum_le_sum
    intro S _
    have he : (e S).card = n - S.card := by simp [e,card_compl]
    have hw : erasureWeight (1 / 2) (e S) = erasureWeight (1 / 2) S := by
      simp only [erasureWeight,ite_self,show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    have hp := erasureWeight_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) S
    unfold g
    rw [hw,he]
    split_ifs <;> first | omega | linarith
  rw [sum_add_distrib,Equiv.sum_comp e] at h
  rw [sum_filter]
  change 1 / 2 ≤ ∑ S, g S
  linarith only [h]

/-- A crude converse convenient for detecting the critical regime.
The sharper estimates for its width use the tilted central band. -/
theorem precision_le (C : CapacityCode (erasureChannel F2 p) n (2 ^ k))
    (hC : 1 - C.fidelity ≤ 1 / 2 ^ l) (hk : 1 ≤ k)
    (hp : 0 < p) (hp' : p < 1 / 2) :
    l * log 2 ≤ log 8 - n * log (2 * p) := by
  have hh : (2*p)^n * (1 / 2) ≤ 4 * (1 / 2 ^ l) := by
    refine (mul_le_mul_of_nonneg_left (fair_tail n hk) (by positivity)).trans ?_
    refine le_trans ?_ ((C.erasure_tail_le hp.le (by linarith) hk).trans
      (mul_le_mul_of_nonneg_left hC (by norm_num)))
    rw [mul_sum]
    refine sum_le_sum fun S _ => ?_
    rw [erasureWeight,erasureWeight]
    have he : (2*p)^n = ∏ _ : Fin n, (2*p) := by simp
    rw [he,← prod_mul_distrib]
    apply Finset.prod_le_prod₀ (fun i _ => by split <;> nlinarith)
    intro i _
    split <;> linarith
  rw [le_sub_iff_add_le,← exp_le_exp,Real.exp_add,exp_natCast_mul,exp_natCast_mul,
    exp_log (by norm_num),exp_log (by positivity),exp_log (by norm_num)]
  field_simp at hh
  linarith only [hh]

variable {ι : Type*} {f : Filter ι} {K L : ι → ℕ} {P : ι → ℝ}

/-- At the critical point, moderate deviations at the optimum follow
from increasing precision alone. -/
theorem half_moderate (hv : ∀ᶠ i in f, 0 < P i ∧ P i < 1 / 2)
    (hp : Tendsto P f (𝓝 (1 / 2)))
    (hk : ∀ᶠ i in f, 1 ≤ K i) (hl : Tendsto L f atTop) :
    Moderate f (fun i => minimum (K i) (L i) (P i)) L P := by
  let M (i : ι) := minimum (K i) (L i) (P i)
  have hn : ∀ᶠ i in f, 0 < M i := by
    filter_upwards [hv,hk,hl.eventually (eventually_ge_atTop 2)] with i hi hj hh
    exact hj.trans (logical_le_minimum _ hh hi.1 hi.2)
  refine ⟨?_,hl,?_⟩
  · filter_upwards [hv,hn] with i hi hm
    exact ⟨hm,hi.1,by linarith [hi.2]⟩
  have ht : Tendsto (fun i => L i / (M i : ℝ)) f (𝓝 0) := by
    have hlog := ((hp.const_mul 2).log (by norm_num)).neg.mul_const (2 / log 2)
    norm_num at hlog
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlog
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [hv,hn,hk,hl.eventually (eventually_ge_atTop 6)] with i hi hm hj he
    obtain ⟨C,hC⟩ := minimum_valid (K i) (L i) hi.1 hi.2
    have h := precision_le C hC hj hi.1 hi.2
    have hx : log 8 = 3 * log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num,log_pow]
      norm_num
    have h₂ : 0 < log 2 := log_pos (by norm_num)
    have h₆ : (6 : ℝ) ≤ L i := by exact_mod_cast he
    field_simp
    unfold M
    linarith only [h,hx,mul_le_mul_of_nonneg_right h₆ h₂.le]
  have hu := ht.div (hp.mul (hp.const_sub 1)) (by norm_num)
  rw [zero_div] at hu
  refine hu.congr' <| Eventually.of_forall fun i => ?_
  simp only [Pi.div_apply,div_div,countVariance]
  unfold M
  ring

/-- Positive root of the quadratic describing the width. -/
private theorem root {a b z : ℝ} (hz : 0 < z) (hb : 0 ≤ b) (he : z ^ 2 - 2 * a * z = b) :
    z = a + √(a^2 + b) := by
  have ha : 0 ≤ z - a := by
    apply nonneg_of_mul_nonneg_right _ hz
    nlinarith
  rw [show a^2 + b = (z-a)^2 by linarith, sqrt_sq ha]
  ring

theorem width_identity (hn : 0 < n) (hl : 0 < l) (hp : 0 < p) (hp' : p < 1 / 2) (k : ℕ) :
    let a := gap n k l p / 2 * √(p * (1-p))
    let b := k * (1 - 2*p) / l
    n * (1 - 2*p)^2 / l = (a + √(a^2 + b))^2 := by
  intro a b
  have hq : 0 < 1 - 2*p := by linarith
  have hv : 0 < p * (1-p) := mul_pos hp (by linarith)
  have hs : scale n l p = √n * √(p * (1-p)) * √l := by
    rw [scale,countVariance, mul_assoc (n : ℝ) p,sqrt_mul (by positivity),
      sqrt_mul (by positivity)]
  let z := (1 - 2*p) * √n / √l
  have hz : 0 < z := by unfold z; positivity
  have hn' : 0 < √(n : ℝ) := by positivity
  have hl' : 0 < √(l : ℝ) := by positivity
  have ha : 2 * a * z = (n - (k : ℝ) - 2 * n * p) * (1 - 2*p) / l := by
    unfold a z gap
    rw [hs]
    have := sqrt_pos_of_pos hv
    field_simp
    rw [sq_sqrt (by positivity)]
  have he : z ^ 2 = n * (1 - 2*p)^2 / l := by
    unfold z
    rw [div_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    ring
  rw [← he,← root hz (show 0 ≤ b by unfold b; positivity)
    (by rw [ha,he]; unfold b; ring)]

/-- Crossover constant when `k(1-2p)/l` tends to `c`. -/
def crossover (c : ℝ) :=
  (√(log 2 / 2) + √(log 2 / 2 + c)) ^ 2

private theorem invert_half {N : ι → ℕ} {c : ℝ}
    (hv : ∀ᶠ i in f, 0 < P i ∧ P i < 1 / 2)
    (hp : Tendsto P f (𝓝 (1 / 2)))
    (hn : ∀ᶠ i in f, 0 < N i) (hl : Tendsto L f atTop)
    (hc : Tendsto (fun i => K i * (1 - 2 * P i) / L i) f (𝓝 c))
    (hg : Tendsto (fun i => gap (N i) (K i) (L i) (P i)) f (𝓝 (2 * √(2 * log 2)))) :
    Tendsto (fun i => N i * (1 - 2 * P i)^2 / L i) f (𝓝 (crossover c)) := by
  have ha := (hg.div_const 2).mul ((hp.mul (hp.const_sub 1)).sqrt)
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have he : 2 * √(2 * log 2) / 2 * √(1 / 2 * (1 - 1 / 2)) = √(log 2 / 2) := by
    rw [mul_div_cancel_left₀ _ (by norm_num),← sqrt_mul (by positivity)]
    congr 1
    ring
  rw [he] at ha
  have ht := (ha.add (((ha.pow 2).add hc).sqrt)).pow 2
  rw [sq_sqrt (by positivity)] at ht
  refine ht.congr' ?_
  filter_upwards [hv,hn,hl.eventually (eventually_gt_atTop 0)] with i hi hj hh
  exact (width_identity hj hh hi.1 hi.2 _).symm

/-- **Sharp crossover at half erasure.** The minimum physical block
size and the explicit sufficient prescription have the same limit.
When `k(1-2p) = o(l)`, the coefficient is `2 log 2`. -/
theorem half_width {c : ℝ} (hv : ∀ᶠ i in f, 0 < P i ∧ P i < 1 / 2)
    (hp : Tendsto P f (𝓝 (1 / 2)))
    (hk : ∀ᶠ i in f, 1 ≤ K i) (hl : Tendsto L f atTop)
    (hc : Tendsto (fun i => K i * (1 - 2 * P i) / L i) f (𝓝 c)) :
    Tendsto (fun i => minimum (K i) (L i) (P i) * (1 - 2 * P i)^2 / L i)
      f (𝓝 (crossover c)) ∧
    Tendsto (fun i => provision (K i) (L i) (P i) * (1 - 2 * P i)^2 / L i)
      f (𝓝 (crossover c)) := by
  have hh := half_moderate hv hp hk hl
  obtain ⟨hm,hn⟩ := width_limits hh (hv.mono fun _ hi => hi.2) hk
  refine ⟨invert_half hv hp (hh.valid.mono fun _ hi => hi.1) hl hc hm,
    invert_half hv hp ?_ hl hc hn⟩
  filter_upwards [hh.valid,hv] with i hi hj
  exact hi.1.trans_le (minimum_le_provision _ _ hj.1 hj.2)

theorem crossover_zero : crossover 0 = 2 * log 2 := by
  have := log_pos (by norm_num : (1 : ℝ) < 2)
  rw [crossover,add_zero,← two_mul,mul_pow,sq_sqrt (by positivity)]
  ring

end

end Capacity.Erasure
