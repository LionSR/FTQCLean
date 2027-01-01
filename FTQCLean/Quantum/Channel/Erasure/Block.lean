/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Erasure.Fluctuation
import FTQCLean.Quantum.Channel.Erasure.Sizing

/-!
# Sizing a physical erasure block for a specified logical payload

Inverting the sufficient margin gives a closed whole-qubit prescription.
The minimum physical size is taken over all unassisted codes. Every
feasible size between the optimum and the prescription obeys the same two bounds
on excess width, without any premise about monotonicity of optimal codes.
-/

open Real IsLocalStochastic

namespace Capacity.Erasure

noncomputable section

variable {n k l : ℕ} {p : ℝ}

private theorem solve {b c q z : ℝ} (hb : 0 ≤ b) (hc : 0 < c)
    (hq : 0 < q) (hz : 0 ≤ z) :
    ((b + √(b^2 + q*c)) / q)^2 ≤ z ↔ 2 * b * √z + c ≤ q * z := by
  have he := sq_sqrt hz
  have hs := sqrt_nonneg z
  rw [← Real.le_sqrt (by positivity) hz,div_le_iff₀ hq,add_comm,← le_sub_iff_add_le,
    Real.sqrt_le_iff]
  constructor
  · rintro ⟨_,h⟩
    apply le_of_mul_le_mul_left _ hq
    linarith only [h,congrArg (fun y => q^2*y) he]
  intro h
  have hm : 0 < √z * (√z * q - b) := by
    nlinarith only [h,hc,mul_nonneg hb hs,congrArg (fun y => q*y) he]
  refine ⟨(pos_of_mul_pos_right hm hs).le,?_⟩
  linarith only [mul_le_mul_of_nonneg_left h hq.le,congrArg (fun y => q^2*y) he]

/-- Physical uses sufficient to store `k` qubits to `l` bits of precision. -/
def provision (k l : ℕ) (p : ℝ) : ℕ :=
  let q := 1 - 2*p
  let b := √(2 * p * (1-p) * logBudget l)
  let c := (k : ℝ) + logBudget l + ((l + 1 : ℕ) : ℝ)
  ⌈((b + √(b^2 + q*c)) / q)^2⌉₊

/-- The rounded formula is exactly the first integer passing the sufficient
margin. -/
theorem provision_le (hp : 0 < p) (hp' : p < 1 / 2) :
    provision k l p ≤ n ↔ k + erasureMargin n l p ≤ n := by
  have hx := logBudget_pos l
  have hv : 0 ≤ 2 * p * (1-p) * logBudget l := by
    have : 0 < 1 - p := by linarith
    positivity
  unfold provision
  dsimp only
  rw [Nat.ceil_le,solve (sqrt_nonneg _) (by positivity) (by linarith) (by positivity),
    erasureMargin,varianceAllowance,show 2 * (n : ℝ) * p * (1-p) * logBudget l =
      2 * p * (1-p) * logBudget l * n by ring,sqrt_mul hv]
  constructor <;> intro h <;> linarith only [h]

/-- A certificate of existence at any length passing the rounded formula. -/
theorem provision_valid (hp : 0 < p) (hp' : p < 1 / 2) (hn : provision k l p ≤ n) :
    k ∈ feasible n p (1 / 2 ^ l) :=
  exists_erasure_of_margin hp (by linarith) ((provision_le hp hp').mp hn)

/-- Minimum physical qubit count over all channel codes. -/
def minimum (k l : ℕ) (p : ℝ) :=
  sInf {n | k ∈ feasible n p (1 / 2 ^ l)}

theorem minimum_le (hn : k ∈ feasible n p (1 / 2 ^ l)) : minimum k l p ≤ n :=
  Nat.sInf_le hn

theorem minimum_le_provision (k l : ℕ) (hp : 0 < p) (hp' : p < 1 / 2) :
    minimum k l p ≤ provision k l p :=
  minimum_le (provision_valid hp hp' le_rfl)

theorem minimum_valid (k l : ℕ) (hp : 0 < p) (hp' : p < 1 / 2) :
    k ∈ feasible (minimum k l p) p (1 / 2 ^ l) :=
  Nat.sInf_mem (s := {n | k ∈ feasible n p (1 / 2 ^ l)})
    ⟨provision k l p,provision_valid hp hp' le_rfl⟩

theorem logical_le_minimum (k : ℕ) (hl : 2 ≤ l) (hp : 0 < p) (hp' : p < 1 / 2) :
    k ≤ minimum k l p := by
  obtain ⟨C,hC⟩ := minimum_valid k l hp hp'
  apply ErasureSizing.logical_le hp.le (by linarith) C
  refine hC.trans_lt (one_div_lt_one_div_of_lt (by norm_num) ?_)
  conv_lhs => rw [← pow_one (2 : ℝ)]
  exact pow_lt_pow_right₀ (by norm_num) hl

private theorem margin_mono {m : ℕ} (hm : m ≤ n) (hp : 0 < p) (hp' : p < 1 / 2) :
    erasureMargin m l p ≤ erasureMargin n l p := by
  have := logBudget_pos l
  have : 0 < 1 - p := by linarith
  unfold erasureMargin varianceAllowance
  gcongr

/-- A finite sandwich that prices even the last whole-qubit rounding. -/
theorem sandwich (hp : 0 < p) (hp' : p < 1 / 2) (hk : 1 ≤ k) (hl : 4 ≤ l)
    (hf : k ∈ feasible n p (1 / 2 ^ l)) (hhi : n ≤ provision k l p) :
    erasureNecessary n l p ≤ n - (k : ℝ) ∧
      n - (k : ℝ) < erasureMargin n l p + 1 := by
  have hn := (logical_le_minimum k (l := l) (by omega) hp hp').trans (minimum_le hf)
  have hpos : 0 < n := by omega
  constructor
  · obtain ⟨C,hC⟩ := hf
    exact C.erasure_necessary hC hpos hk hl hp (by linarith)
  have hh : ¬ provision k l p ≤ n-1 := by omega
  rw [provision_le hp hp'] at hh
  have hu := margin_mono (l := l) (Nat.sub_le n 1) hp hp'
  rw [Nat.cast_sub hpos,Nat.cast_one] at hh
  linarith

end

end Capacity.Erasure
