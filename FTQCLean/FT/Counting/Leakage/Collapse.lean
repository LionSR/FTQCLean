/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Leakage.Twirl
import FTQCLean.FT.Counting.Percolation.ToricErasureRank

/-!
# A distance-independent obstruction to persistent leakage

A strengthening of R3 of `docs/new-results/leakage-surface.tex` for the
same independent mechanism law. With independent uniform final labels
on the leaked data wires, the error is at least `15/32` as soon as
`T p ≥ log 2`, and tends to at least `15/16` with the side length for
fixed survival probability below one third. There is no logarithmic
factor in the side length. The estimates apply even if all the leaked
locations are reported to the decoder.

A leak may act at the final idle of its own round, as allowed by
`footprintPersistent`. Thus we use all `T` trials. For bounded lifetime
replace `T` by `min ℓ T` with the same decoder-independent estimates.
The mechanism model permits a silent history up to that last idle.
-/

open Finset Filter Topology Toric.Percolation

namespace Toric.Extraction.Leakage

variable {L T m ℓ : ℕ} {p : ℝ}

namespace Idle

/-- Upper bound on the survival probability in a window of `m` trials. -/
theorem survival_le (hp' : p ≤ 1) {a : ℝ} (ha : 0 < a) (h : Real.log a ≤ m * p) :
    (1 - p) ^ m ≤ 1 / a := by
  calc
    _ ≤ Real.exp (-p) ^ m :=
      pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-p)]) _
    _ = Real.exp (-(m * p)) := by rw [← Real.exp_natCast_mul, mul_neg]
    _ ≤ Real.exp (-Real.log a) := Real.exp_le_exp.mpr (neg_le_neg h)
    _ = _ := by rw [Real.exp_neg, Real.exp_log ha, one_div]

variable (hm : m ≤ T) (hT : 1 ≤ T) (hL : 2 ≤ L)
  (D : Finset (Mech L T) → Decoder L)

/-- All side lengths, even given every leakage flag and time. -/
theorem failure_ge_half_erased (hp : 0 ≤ p) (hp' : p ≤ 1) (h : (1 - p) ^ m ≤ 1 / 2) :
    15 / 32 ≤ informedFailure hm hT hL p D := by
  have h0 := pow_nonneg (sub_nonneg.mpr hp') m
  refine le_trans ?_ ((least_informedFailure hm hT hL hp hp').2 (Set.mem_range_self D))
  have hb := (toricCode L hL).toStabCode.meanErasureRisk_ge_half
    (q := fun _ => 1 - (1 - p) ^ m) (fun _ => by linarith) (fun _ => by linarith)
  rw [numLogical_toricCode] at hb
  norm_num at hb ⊢
  exact hb

/-- A sufficient duration for `15/32` failure needs no dependence on `L`. -/
theorem failure_ge_of_log_two (hp : 0 ≤ p) (hp' : p ≤ 1) (h : Real.log 2 ≤ m * p) :
    15 / 32 ≤ informedFailure hm hT hL p D :=
  failure_ge_half_erased hm hT hL D hp hp' (survival_le hp' (by norm_num) h)

/-- At most a fraction `r < 1/3` of the wires survive in expectation.
Use a common upper bound `r` to allow rates and lifetimes to vary with `L`. -/
theorem failure_ge_of_survival_le (hp : 0 ≤ p) (hp' : p ≤ 1)
    {r : ℝ} (h : (1 - p) ^ m ≤ r) (hr : r < 1 / 3) :
    15 / 16 * (1 - cutWrapBound L r) ≤ informedFailure hm hT hL p D := by
  have h0 := pow_nonneg (sub_nonneg.mpr hp') m
  refine le_trans (toric_erasure_high hL (h0.trans h) hr).1 ?_
  refine le_trans ?_ ((least_informedFailure hm hT hL hp hp').2 (Set.mem_range_self D))
  exact StabCode.meanErasureRisk_mono _ (fun _ => by linarith) (fun _ => by linarith)
    (fun _ => by linarith)

theorem bound_sixth (L : ℕ) :
    cutWrapBound L (1 / 6) = 2 * L / 3 * (1 / 2 : ℝ) ^ L := by
  unfold cutWrapBound
  rw [show 3 * (1 / 6 : ℝ) = 1 / 2 by norm_num]
  ring

private theorem sixth_le (hL : 2 ≤ L) : cutWrapBound L (1 / 6) ≤ 1 / 3 := by
  rw [bound_sixth]
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ L hL ih =>
    rw [Nat.cast_succ, pow_succ]
    have h' : (2 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ L),
      show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ L by positivity]

/-- After `log 6 / p` rounds the error exceeds one half for every side
length, already including `L = 2`. -/
theorem failure_ge_of_log_six (hp : 0 ≤ p) (hp' : p ≤ 1) (h : Real.log 6 ≤ m * p) :
    5 / 8 ≤ informedFailure hm hT hL p D := by
  refine le_trans ?_ (failure_ge_of_survival_le hm hT hL D hp hp'
    (survival_le hp' (by norm_num) h) (by norm_num))
  linarith [sixth_le hL]

/-- For any fixed survival bound below one third, increasing the code
distance drives the *optimal informed* failure to `15/16`. -/
theorem tendsto_optimal_of_survival {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 3) :
    Tendsto (fun n : ℕ => (toricCode (n + 2) (by omega)).toStabCode.meanErasureRisk
      (fun _ => 1 - r)) atTop (𝓝 (15 / 16)) := by
  have ht := tendsto_cutWrapBound hr0 hr
  have ht' := ht.comp (tendsto_add_atTop_nat 2)
  have he := (tendsto_const_nhds (x := (15 / 16 : ℝ))).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub ht')
  rw [sub_zero, mul_one] at he
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le he tendsto_const_nhds
    (fun n => (toric_erasure_high (L := n + 2) (by omega) hr0 hr).1)
    (fun n => (toric_erasure_high (L := n + 2) (by omega) hr0 hr).2)

end Idle

open Classical in
/-- **Persistent leakage, without the log-distance penalty.**
A single normalized ensemble has the exact product mechanism law at rate
`p`, and defeats all record-based Pauli corrections. The same ensemble
obeys the second, stronger estimate at every admissible survival bound.
The finite-time condition concerns only the leakage rate and duration. -/
theorem persistent_leakage_constant_time (hL : 2 ≤ L) (hT : 1 ≤ T)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (h : Real.log 2 ≤ T * p) :
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Ω → ℝ) (M : Ω → Finset (Mech L T))
      (A : Ω → FaultAssignment L T),
      (∀ ω, 0 ≤ w ω) ∧ (∑ ω, w ω = 1) ∧
      fiberWeight M w = faultWeight (rate 0 p) ∧
      (∀ ω, Mechanism.Explains footprintPersistent (A ω) (M ω)) ∧
      ∀ D : Finset (Mech L T) → Idle.Decoder L,
        let err := ∑ ω with RecordFailure hL (A ω) (D (M ω)), w ω
        15 / 32 ≤ err ∧
        (Real.log 6 ≤ T * p → 5 / 8 ≤ err) ∧
        ∀ r : ℝ, (1 - p) ^ T ≤ r → r < 1 / 3 →
          15 / 16 * (1 - cutWrapBound L r) ≤ err := by
  refine ⟨Idle.Sample L T, inferInstance, Idle.weight p, Prod.fst,
    Idle.assignment le_rfl hT, Idle.weight_nonneg hp hp', Idle.weight_sum p,
    Idle.mechanism_law p, Idle.explains_persistent le_rfl hT, fun D => ?_⟩
  exact ⟨Idle.failure_ge_of_log_two le_rfl hT hL D hp hp' h,
    Idle.failure_ge_of_log_six le_rfl hT hL D hp hp',
    fun _ hs hr => Idle.failure_ge_of_survival_le le_rfl hT hL D hp hp' hs hr⟩

end Toric.Extraction.Leakage
