/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.Capacity
import FTQCLean.FT.Noise.TailBounds.CountVariance

/-!
# Finite redundancy at prescribed entanglement fidelity

A finite refinement of the random stabilizer argument in `ErasureCapacity`.
The excess over `2 n p` is twice the binomial standard deviation times
`√(2 x)`, plus only a term linear in the requested log-precision.
-/

open Finset Real IsLocalStochastic

namespace Capacity

variable {n k l : ℕ} {p : ℝ}

theorem erasureWeight_eq_faultWeight {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℝ) :
    @erasureWeight ι _ _ p = faultWeight (fun _ => p) := by
  funext S
  rw [erasureWeight_eq,faultWeight,prod_const,prod_const,card_compl]

/-- The binomial upper tail priced in units of the standard deviation. -/
theorem erasureWeight_tail (hn : 0 < n) (hp : 0 < p) (hp' : p < 1) {x : ℝ} (hx : 0 < x) :
    ∑ S : Finset (Fin n) with ⌊varianceAllowance n p x⌋₊ < S.card,
      erasureWeight p S ≤ exp (-x) := by
  have hw := isLocalStochastic_faultWeight (Loc := Fin n)
    (p := fun _ => p) (fun _ => hp.le) (fun _ => hp'.le)
  have h := hw.count_variance (by simpa using hn) hp hp' hx
  rw [Fintype.card_fin,← erasureWeight_eq_faultWeight] at h
  refine le_trans ?_ h
  refine sum_le_sum_of_subset_of_nonneg ?_ fun S _ _ => erasureWeight_nonneg hp.le hp'.le S
  intro S hS
  exact mem_filter.mpr ⟨mem_univ _, (Nat.lt_of_floor_lt (mem_filter.mp hS).2).le⟩

/-- Natural log inverse error, with a factor of two for the two error terms. -/
noncomputable def logBudget (l : ℕ) := ((l + 1 : ℕ) : ℝ) * log 2

theorem logBudget_pos (l : ℕ) : 0 < logBudget l :=
  mul_pos (by positivity) (log_pos (by norm_num))

/-- **Sufficient redundancy for infidelity `2⁻ˡ`.** -/
noncomputable def erasureMargin (n l : ℕ) (p : ℝ) : ℝ :=
  2 * varianceAllowance n p (logBudget l) + (l + 1 : ℕ)

/-- A finite guarantee for the actual encoder and decoder of a channel
code. The leading fluctuation term is sharp in the moderate deviation regime. -/
theorem exists_erasure_of_margin (hp : 0 < p) (hp' : p < 1)
    (hb : k + erasureMargin n l p ≤ n) :
    ∃ C : CapacityCode (erasureChannel F2 p) n (2 ^ k),
      1 - C.fidelity ≤ 1 / 2 ^ l := by
  let x := logBudget l
  have hx : 0 < x := logBudget_pos l
  have ha : 0 ≤ varianceAllowance n p x := by
    unfold varianceAllowance
    positivity
  let t := ⌊varianceAllowance n p x⌋₊
  have ht : k + 2 * t + (l + 1) ≤ n := by
    have h : (k : ℝ) + 2 * (t : ℝ) + ((l + 1 : ℕ) : ℝ) ≤ n := by
      rw [add_assoc]
      exact le_trans (by unfold erasureMargin; gcongr; exact Nat.floor_le ha) hb
    exact_mod_cast h
  have hn : 0 < n := by omega
  have he := erasureWeight_tail hn hp hp' hx
  rw [show exp (-x) = 1 / 2 ^ (l + 1) by
    rw [exp_neg,show x = ((l+1 : ℕ) : ℝ) * log 2 from rfl,
      exp_natCast_mul,exp_log (by norm_num),one_div]] at he
  have hw : (4 : ℝ) ^ t * 2 ^ k / 2 ^ n ≤ 1 / 2 ^ (l+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm ((4 : ℝ)^t),
      show (4 : ℝ) = 2 ^ 2 by norm_num,← pow_mul,← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) ht
  obtain ⟨C,hC⟩ := exists_capacityCode_erasureChannel_fidelity_ge hp.le hp'.le
    (by omega : k ≤ n) t
  refine ⟨C,le_trans (by linarith only [hC] :
    1 - C.fidelity ≤ (∑ S : Finset (Fin n) with t < S.card, erasureWeight p S) +
      4 ^ t * 2 ^ k / 2 ^ n) ?_⟩
  refine (add_le_add he hw).trans_eq ?_
  rw [pow_succ]
  ring

end Capacity
