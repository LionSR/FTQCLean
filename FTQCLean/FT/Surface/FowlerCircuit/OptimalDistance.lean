/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.CircuitConverse
import FTQCLean.FT.Surface.FowlerCircuit.UnitScaling
import FTQCLean.FT.Surface.FowlerCircuit.PassageSizing
import FTQCLean.FT.Counting.Peierls.CrossingResources
import Mathlib.Data.Nat.Log

/-!
# Optimizing over all syndrome decoders of the reset circuit

New two-sided resource bounds for the physical memory experiment
of Fowler (arXiv:1206.0800v2, Fig. 2), including six steps. The
minimum ranges over every positive patch distance and every decoder
in the model. The upper bound is achieved using ordinary blossom.
-/

open ComposableFT MatchingGraph

namespace FowlerCircuit.Sizing

variable {b : CheckBasis} {p h : ℝ} {m T d a k : ℕ}

/-- A distance for which **some** decoder attains the requested accuracy. -/
def Attainable (b : CheckBasis) (p h : ℝ) (T k d : ℕ) : Prop :=
  1 ≤ d ∧ ∃ dec : Decoder (problem b (d - 1) T),
    tvDist (memoryLaw p h dec) (pointDistOn (some 0)) ≤ 1 / 2 ^ k

theorem attainable_succ : Attainable b p h T k (m + 1) ↔
    ∃ dec : Decoder (problem b m T),
      tvDist (memoryLaw p h dec) (pointDistOn (some 0)) ≤ 1 / 2 ^ k := by
  simp [Attainable]

/-- The optimum, with the unused value zero when no distance works. -/
noncomputable def optimalDistance (b : CheckBasis) (p h : ℝ) (T k : ℕ) : ℕ := by
  classical
  exact if hw : ∃ d, Attainable b p h T k d then Nat.find hw else 0

theorem Attainable.optimal (hw : Attainable b p h T k d) :
    Attainable b p h T k (optimalDistance b p h T k) ∧ optimalDistance b p h T k ≤ d := by
  classical
  have he : ∃ d, Attainable b p h T k d := ⟨d,hw⟩
  rw [optimalDistance,dite_eq_left he]
  exact ⟨Nat.find_spec he,Nat.find_min' he hw⟩

/-- The necessary comparison for a general Hadamard-step rate. -/
theorem Attainable.necessary {u v : ℕ}
    (hw : Attainable b p h T k (m + 1)) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hk : 1 ≤ k) (hv : 0 < v)
    (hu : 2 * u ≤ v) (he : (u : ℝ) / v = 2 * p / 3) :
    Necessary u v (2 * (T + 1) * (m + 1)) k m := by
  obtain ⟨dec,hd⟩ := attainable_succ.mp hw
  apply necessary_of_crossingBound hv hu hk
  rw [he]
  exact (tvDist_memoryLaw_ge hp hp1 hh hh1 dec).trans hd

/-- The eight-step schedule supplies twice as many crossings. -/
theorem Attainable.eightStep_necessary {u v : ℕ}
    (hw : Attainable b p p T k (m + 1)) (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hk : 1 ≤ k) (hv : 0 < v) (hu : 2 * u ≤ v) (he : (u : ℝ) / v = 2 * p / 3) :
    Necessary u v (4 * (T + 1) * (m + 1)) k m := by
  obtain ⟨dec,hd⟩ := attainable_succ.mp hw
  apply necessary_of_crossingBound hv hu hk
  rw [he]
  exact (eightStep_tvDist_ge hp hp1 dec).trans hd

/-- The cost of increasing both lifetime and target accuracy, in bits. -/
def demand (T k : ℕ) : ℕ := k + Nat.log 2 (T + 1)

/-- Converse at arbitrary physical rate. The ceiling in the exponent
works for odd and even distances. -/
theorem Attainable.budget (hw : Attainable b p h T k d) (hp : 0 ≤ p)
    (hp1 : p ≤ 1 / 2) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hk : 1 ≤ k) :
    (T + 1 : ℝ) * (2 ^ k - 2) * (4 * p / 3) ^ ((d + 1) / 2) ≤ (1 : ℝ) := by
  cases d with
  | zero => exact False.elim (by have := hw.1; omega)
  | succ m =>
    obtain ⟨dec,hd⟩ := attainable_succ.mp hw
    have h' := crossing_budget (by positivity) (by linarith : 2 * p / 3 ≤ 1 / 2) hk
      ((tvDist_memoryLaw_ge hp hp1 hh hh1 dec).trans hd)
    rw [show 4 * p / 3 = 2 * (2 * p / 3) by ring]
    push_cast at h'
    exact h'

/-- Each additional distance unit pays for at most `a+5` bits in this
rate range, up to rounding. -/
theorem Attainable.demand_le (hw : Attainable b p h T k d)
    (hlo : 1 / 2 ^ (2 * a + 10) ≤ p) (hp1 : p ≤ 1 / 2)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hk : 2 ≤ k) :
    demand T k ≤ (a + 5) * (d + 1) + 1 := by
  have hp : 0 ≤ p := le_trans (by positivity) hlo
  have hd := hw.budget hp hp1 hh hh1 (by omega)
  have hl : (2 : ℝ) ^ Nat.log 2 (T + 1) ≤ T + 1 := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero T)
  have hk2 : (4 : ℝ) ≤ 2 ^ k :=
    le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ (by norm_num) hk)
  have he : (2 : ℝ) ^ demand T k * (1 / 2 ^ (2 * a + 10)) ^ ((d + 1) / 2) ≤ 2 := by
    rw [demand,pow_add,mul_comm ((2 : ℝ) ^ k)]
    calc
      _ ≤ (T + 1 : ℝ) * (2 * (2 ^ k - 2)) * (4 * p / 3) ^ ((d + 1) / 2) := by
        have hnn : 0 ≤ 2 * ((2 : ℝ) ^ k - 2) := by linarith
        gcongr ?_ * ?_ * ?_ ^ _ <;> linarith
      _ ≤ 2 := by linarith only [hd]
  rw [one_div_pow,← pow_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),
    ← pow_succ'] at he
  have hu := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp he
  refine hu.trans (Nat.add_le_add_right ?_ 1)
  rw [show 2 * a + 10 = (a + 5) * 2 by omega,mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

/-- A sufficient distance with one logarithmic correction for patch width. -/
def distanceCap (T k a : ℕ) : ℕ :=
  let N := demand T k
  max 2 ((N + Nat.clog 2 (N + 1) + 4 + a - 1) / a)

theorem distanceCap_ge_two (T k a : ℕ) : 2 ≤ distanceCap T k a := le_max_left _ _

theorem distanceCap_le (ha : 2 ≤ a) (T k : ℕ) :
    a * distanceCap T k a ≤ demand T k + Nat.clog 2 (demand T k + 1) + 4 + 2 * a := by
  unfold distanceCap
  dsimp only
  rw [mul_max_of_nonneg _ _ (Nat.zero_le a)]
  refine max_le (by omega) ?_
  exact (Nat.mul_div_le _ _).trans (by omega)

theorem distanceCap_budget (ha : 2 ≤ a) (T k : ℕ) :
    4 * (T + 2) * distanceCap T k a * 2 ^ k ≤ 2 ^ (a * distanceCap T k a) := by
  let N := demand T k
  let j := Nat.clog 2 (N + 1)
  let d := distanceCap T k a
  have hj : j ≤ N := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  have ha' : 0 < a := by omega
  have hceil : N + j + 4 ≤ a * d := by
    have h : (N + j + 4 + a - 1) / a < d + 1 := Nat.lt_succ_of_le (le_max_right _ _)
    rw [Nat.div_lt_iff_lt_mul ha', Nat.succ_mul,mul_comm d] at h
    omega
  have hd : d ≤ 2 * (N + 1) := by
    refine max_le (by omega) ?_
    rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul ha', Nat.succ_mul]
    have h := Nat.mul_le_mul_left (2 * (N + 1)) ha
    change (N + j + 4 + a - 1) < _
    omega
  have hT : (T + 2) * 2 ^ k ≤ 2 * 2 ^ N := by
    have hl : T + 2 ≤ 2 ^ (Nat.log 2 (T + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by decide) _
    refine (Nat.mul_le_mul_right _ hl).trans_eq ?_
    unfold N demand
    rw [pow_succ,pow_add]
    ring
  calc
    _ = 4 * d * ((T + 2) * 2 ^ k) := by ring
    _ ≤ 4 * (2 * (N + 1)) * (2 * 2 ^ N) := by gcongr
    _ ≤ 4 * (2 * 2 ^ j) * (2 * 2 ^ N) := by
      have : N + 1 ≤ 2 ^ j := Nat.le_pow_clog (by decide) _
      gcongr
    _ = 2 ^ (N + j + 4) := by rw [pow_add,pow_add]; ring
    _ ≤ 2 ^ (a * d) := Nat.pow_le_pow_right (by decide) hceil

theorem rate_bits (ha : 2 ≤ a)
    (hhp : h ≤ p) (hhi : p ≤ 1 / 2 ^ (2 * a + 8)) :
    4 * (68 * p + 20 * h) * (2 ^ a + 3) ^ 2 ≤ 5 := by
  have h4 : (4 : ℝ) ≤ 2 ^ a :=
    le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ (by norm_num) ha)
  calc
    _ ≤ ((352 : ℝ) * (1 / 2 ^ (2 * a + 8))) * ((7 : ℝ) / 4 * 2 ^ a) ^ 2 := by
      gcongr ?_ * ?_ ^ 2 <;> linarith
    _ ≤ 5 := by
      rw [pow_add,mul_comm 2 a,pow_mul,mul_pow,← mul_div_assoc,mul_one,
        div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith [show 0 ≤ ((2 : ℝ) ^ a) ^ 2 by positivity]

/-- A witness on the **unsubdivided** graph. -/
theorem distanceCap_works (b : CheckBasis) (ha : 2 ≤ a) (hp : 0 ≤ p)
    (hh : 0 ≤ h) (hhp : h ≤ p) (hhi : p ≤ 1 / 2 ^ (2 * a + 8)) (T k : ℕ) :
    tvDist (memoryLaw p h (blossomDecoder b (distanceCap T k a - 1) T))
      (pointDistOn (some 0)) ≤ 1 / 2 ^ k := by
  have hd := distanceCap_ge_two T k a
  refine unit_tvDist_of_bits ha hp hh hhp (rate_bits ha hhp hhi) (by omega) ?_
  rw [Nat.sub_add_cancel (by omega : 1 ≤ distanceCap T k a)]
  exact distanceCap_budget ha T k

/-- **Two-sided optimum.** For any physical rate in the indicated
band the least distance exists, obeys the converse and is no larger
than a patch sized for the standard unit weight decoder. -/
theorem optimalDistance_bounds (b : CheckBasis) (ha : 2 ≤ a) (hk : 2 ≤ k)
    (hlo : 1 / 2 ^ (2 * a + 10) ≤ p) (hhi : p ≤ 1 / 2 ^ (2 * a + 8))
    (hh : 0 ≤ h) (hhp : h ≤ p) (T : ℕ) :
    let d := optimalDistance b p h T k
    Attainable b p h T k d ∧ demand T k ≤ (a + 5) * (d + 1) + 1 ∧
      d ≤ distanceCap T k a := by
  have hp := hh.trans hhp
  have hp1 : p ≤ 1 / 2 := by
    refine hhi.trans (one_div_le_one_div_of_le (by norm_num) ?_)
    exact le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ 1) (pow_le_pow_right₀ (by norm_num) (by omega))
  have hw : Attainable b p h T k (distanceCap T k a) :=
    ⟨le_trans (by decide) (distanceCap_ge_two _ _ _),_,
      distanceCap_works b ha hp hh hhp hhi T k⟩
  exact ⟨hw.optimal.1,hw.optimal.1.demand_le hlo hp1 hh (by linarith) hk,hw.optimal.2⟩

end FowlerCircuit.Sizing
