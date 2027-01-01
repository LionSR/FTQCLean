/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.Error
import FTQCLean.Quantum.Channel.Erasure.Normal
import FTQCLean.Quantum.Channel.Erasure.Slack

/-!
# A two-sided finite binomial approximation for optimal error

The two bounds evaluate the *same* erasure-count tail at half the
redundancy, shifted to either side by order `(log n)²` counts. The
additive errors tend to zero, including at the transition itself.
-/

open Finset Filter Real
open scoped Topology

namespace Capacity.Erasure

open ErasurePair

noncomputable section

variable {n k : ℕ} {p : ℝ}

/-- Half the redundancy in loss-count units. -/
def edge (n k : ℕ) := ((n : ℝ) - k) / 2

/-- Convert natural log dimension to erased qubits. -/
def shift (p : ℝ) (n : ℕ) := slack p 2 n / (2 * log 2)

/-- **Lower bound for every decoder**, even if the logical dimension
is larger than the physical input dimension. -/
theorem error_lower_code (C : CapacityCode (erasureChannel F2 p) n (2 ^ k))
    (hn : 0 < n) (hp : 0 < p) (hp' : p < 1 / 2) :
    tail n p (edge n k + shift p n) - √(3 / price p n) ≤ 1 - C.fidelity := by
  have h := shifted_tail C hn hp hp'
  rw [show Fintype.card F2 = 2 from ZMod.card _] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  unfold tail
  refine sum_congr ?_ fun _ _ => rfl
  ext S
  rw [mem_filter,mem_filter]
  simp only [mem_univ,true_and]
  simp only [beyond,Nat.cast_ofNat,Nat.cast_pow,log_pow,edge,shift]
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  rw [add_comm,← lt_sub_iff_add_lt,div_lt_iff₀ (by positivity)]
  constructor <;> intro hh <;> linarith only [hh]

/-- Charge full weight to patterns above the shifted threshold,
and at most `1 / price` elsewhere. -/
theorem error_upper_code (hn : 0 < n) (hk : k ≤ n) (hp : 0 < p) (hp' : p < 1 / 2) :
    ∃ C : CapacityCode (erasureChannel F2 p) n (2 ^ k),
      1 - C.fidelity ≤ tail n p (edge n k - shift p n) + 1 / price p n := by
  have hq : p ≤ 1 := by linarith
  obtain ⟨C,hC⟩ := exists_capped hp.le hq hk
  refine ⟨C,hC.trans ?_⟩
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨h₁,hf⟩ := price_bounds hn hp hp'
  have he := zero_lt_one.trans (h₁.trans_le hf)
  rw [tail,sum_filter]
  conv_rhs =>
    arg 2
    rw [← mul_one (1 / price p n)]
    rhs; rw [← sum_erasureWeight (ι := Fin n) p]
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun S _ => ?_
  have hw := erasureWeight_nonneg hp.le hq S
  split
  · exact (mul_le_of_le_one_left hw (min_le_left _ _)).trans
      (le_add_of_nonneg_right (by positivity))
  next h =>
    rw [zero_add]
    refine mul_le_mul_of_nonneg_right ?_ hw
    rw [capped_eq]
    refine (min_le_right _ _).trans ?_
    have hh : ((S.card : ℝ) - (n-k : ℝ)/2) * (2 * log 2) ≤ -slack p 2 n := by
      have hx : shift p n ≤ edge n k - (S.card : ℝ) := by linarith
      rw [shift,div_le_iff₀ (by positivity),edge] at hx
      linarith only [hx]
    have h₄ : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num,log_pow]
      norm_num
    rw [h₄,one_div,← exp_log he,← exp_neg,exp_le_exp]
    exact hh.trans (neg_le_neg (log_le_slack hn hp hp' 2))

/-- Finite interval containing the infimum of error over *all* codes. -/
theorem binomial_bounds (hn : 0 < n) (hk : k ≤ n) (hp : 0 < p) (hp' : p < 1 / 2) :
    tail n p (edge n k + shift p n) - √(3 / price p n) ≤ error n k p ∧
    error n k p ≤ tail n p (edge n k - shift p n) + 1 / price p n := by
  have hq : p ≤ 1 := by linarith
  obtain ⟨C,hC⟩ := error_upper_code hn hk hp hp'
  exact ⟨le_error hp.le hq hk (fun D => error_lower_code D hn hp hp'),
    (error_le hp.le hq C).trans hC⟩

theorem shift_small (hp : 0 < p) (hp' : p < 1 / 2) :
    Tendsto (fun n => shift p n / deviation n p) atTop (𝓝 0) := by
  have ht := (slack_small hp hp' 2).div_const (2 * log 2 * √(p * (1-p)))
  rw [zero_div] at ht
  refine ht.congr' <| Eventually.of_forall fun n => ?_
  unfold shift deviation
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- Difference from the capacity line in units of twice the binomial
standard deviation. -/
def position (n k : ℕ) (p : ℝ) := (edge n k - n*p) / deviation n p

theorem position_eq (n k : ℕ) (p : ℝ) :
    position n k p = (n * (1 - 2*p) - k) / (2 * deviation n p) := by
  unfold position edge
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

/-- **Exact Gaussian transition for the optimal error.** A code
exists on the upper-bound side and the lower bound ranges over all
unassisted quantum codes. -/
theorem error_limit {ι : Type*} {f : Filter ι} {N K : ι → ℕ} {z : ℝ}
    (hp : 0 < p) (hp' : p < 1 / 2) (hn : Tendsto N f atTop)
    (hk : ∀ᶠ i in f, K i ≤ N i)
    (hz : Tendsto (fun i => position (N i) (K i) p) f (𝓝 z)) :
    Tendsto (fun i => error (N i) (K i) p) f (𝓝 (FiniteCLT.upper z)) := by
  have hq : p < 1 := by linarith
  have hs := (shift_small hp hp').comp hn
  have ht := (price_tends hp hp').comp hn
  have hlo := tail_limit (T := fun i => edge (N i) (K i) + shift p (N i)) hp hq hn
    (z := z) (by
      have hh := hz.add hs
      rw [add_zero] at hh
      refine hh.congr' <| Eventually.of_forall fun i => ?_
      simp only [Function.comp_apply,position]
      ring)
  have hhi := tail_limit (T := fun i => edge (N i) (K i) - shift p (N i)) hp hq hn
    (z := z) (by
      have hh := hz.sub hs
      rw [sub_zero] at hh
      refine hh.congr' <| Eventually.of_forall fun i => ?_
      simp only [Function.comp_apply,position]
      ring)
  have h₁ := hlo.sub (ht.const_div_atTop 3).sqrt
  have h₂ := hhi.add (ht.const_div_atTop 1)
  rw [sqrt_zero,sub_zero] at h₁
  rw [add_zero] at h₂
  have hh := hn.eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [hh,hk] with i hi hj
    exact (binomial_bounds hi hj hp hp').1
  filter_upwards [hh,hk] with i hi hj
  exact (binomial_bounds hi hj hp hp').2

end

end Capacity.Erasure
